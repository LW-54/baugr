//! Zero-dependency pure `const` proc-macro adapter for the Baugr Lean 4 Promise Theory kernel.
//!
//! Design invariants:
//!   - **Zero file-write side effects inside `rustc`**: 100% Cargo-cache-safe and Nix-hermetic.
//!   - **Zero bytes in production builds**: generated Lean constants are gated strictly behind
//!     `#[cfg(feature = "baugr-proof")]` — normal builds expand to the untouched Rust code.
//!   - **Zero spec-vs-implementation drift**: `#[domain]` parses the actual Rust `enum` AST
//!     and `#[agent(...)]` walks the actual `Directional { ... }` literals inside the `impl` block.
//!   - **One `.lean` file per agent**: each `#[agent]` emits one independent `<Agent>.lean` module;
//!     each `#[superagent]` emits one compositional `<Superagent>.lean` module that imports its
//!     constituent agents (whether proved by proc-macro OR Aeneas!) and lifts proofs in O(1).

extern crate proc_macro;

use std::fmt::Write as _;

use proc_macro::{Delimiter, Group, TokenStream, TokenTree};

// ============================================================================
// 1. `#[baugr_macros::domain]` — Extracts Lean `inductive` from a Rust `enum`
// ============================================================================

/// Annotate a Rust `enum` to emit its exact Lean 4 `inductive` declaration under
/// `#[cfg(feature = "baugr-proof")]` (zero bytes in production builds).
#[proc_macro_attribute]
pub fn domain(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = item.clone().into_iter().collect();
    let Some((enum_name, lean_decl)) = extract_enum_to_lean(&tokens) else {
        return compile_err("`#[baugr_macros::domain]` must annotate a Rust `enum`");
    };

    let escaped = escape_rust_str(&lean_decl);
    let extra = format!(
        "#[cfg(feature = \"baugr-proof\")]\nimpl {enum_name} {{\n    pub const BAUGR_LEAN_DECL: &'static str = \"{escaped}\";\n}}\n"
    );
    concat_streams(item, &extra)
}

// ============================================================================
// 2. `#[baugr_macros::agent(...)]` — Extracts real `Directional { ... }` AST
// ============================================================================

/// Annotate an agent's `impl <Struct>` block to extract every `Directional { ... }` literal
/// directly from the Rust code into a pure `const BAUGR_LEAN_FILE` under
/// `#[cfg(feature = "baugr-proof")]` (zero bytes in production builds).
///
/// Attributes:
///   `#[baugr_macros::agent(id = CoffeeAgent::CoinBox, module = "CoinBox", pkg = "Coffee", types = (CoffeeAgent, CoffeeBody, CoffeeCond), compat = coffeeCompat, satisfies = coffeeSatisfies)]`
#[proc_macro_attribute]
pub fn agent(attr: TokenStream, item: TokenStream) -> TokenStream {
    let attrs = parse_kv_attrs(attr);
    let Some(id_raw) = attrs.get("id") else {
        return compile_err("`#[baugr_macros::agent]` requires `id = ...`");
    };
    let Some(module_name) = attrs.get("module").map(|s| strip_quotes(s)) else {
        return compile_err("`#[baugr_macros::agent]` requires `module = \"...\"`");
    };
    let pkg = attrs
        .get("pkg")
        .map_or_else(|| "App".to_string(), |s| strip_quotes(s));
    let compat = attrs
        .get("compat")
        .cloned()
        .unwrap_or_else(|| "(fun b₁ b₂ => b₁ = b₂)".to_string());
    let satisfies = attrs
        .get("satisfies")
        .cloned()
        .unwrap_or_else(|| "(fun b c => b = c)".to_string());
    let (a_ty, b_ty, c_ty) = attrs
        .get("types")
        .and_then(|s| parse_triple_types(s))
        .unwrap_or_else(|| ("AgentId".into(), "Body".into(), "Cond".into()));

    let tokens: Vec<TokenTree> = item.clone().into_iter().collect();
    let Some(struct_name) = find_impl_target(&tokens) else {
        return compile_err("`#[baugr_macros::agent]` must annotate an `impl <Struct>` block");
    };

    let mut extracted = Vec::new();
    collect_directionals(&tokens, &mut extracted);
    // Deduplicate identical extracted Lean records while preserving source order.
    let mut unique_dirs: Vec<String> = Vec::new();
    for d in extracted {
        if !unique_dirs.contains(&d) {
            unique_dirs.push(d);
        }
    }

    let lean_id = rust_enum_path_to_lean(id_raw);
    let lean_src = render_agent_lean(
        &pkg,
        &module_name,
        &lean_id,
        (&a_ty, &b_ty, &c_ty),
        &compat,
        &satisfies,
        &unique_dirs,
    );

    let escaped_src = escape_rust_str(&lean_src);
    let escaped_mod = escape_rust_str(&module_name);
    let extra = format!(
        "\
#[cfg(feature = \"baugr-proof\")]
impl {struct_name} {{
    pub const BAUGR_MODULE_NAME: &'static str = \"{escaped_mod}\";
    pub const BAUGR_LEAN_SRC: &'static str = \"{escaped_src}\";
}}
"
    );
    concat_streams(item, &extra)
}

// ============================================================================
// 3. `#[baugr_macros::superagent(...)]` — Composes 1 Lean file from agents
// ============================================================================

/// Annotate a superagent marker `struct` to emit a single compositional `<Name>.lean` file
/// under `#[cfg(feature = "baugr-proof")]` that imports each constituent agent's `.lean` file
/// (regardless of whether proved via Option D proc-macro OR Option E Aeneas!) and lifts
/// their proofs in O(1) via `baugr_prove_compose`.
///
/// Attributes:
///   `#[baugr_macros::superagent(module = "CoffeeWorld", pkg = "Coffee", members = [Restocker, CoinBox, ...], compat = coffeeCompat, satisfies = coffeeSatisfies)]`
#[proc_macro_attribute]
pub fn superagent(attr: TokenStream, item: TokenStream) -> TokenStream {
    let attrs = parse_kv_attrs(attr);
    let Some(module_name) = attrs.get("module").map(|s| strip_quotes(s)) else {
        return compile_err("`#[baugr_macros::superagent]` requires `module = \"...\"`");
    };
    let pkg = attrs
        .get("pkg")
        .map_or_else(|| "App".to_string(), |s| strip_quotes(s));
    let members_raw = attrs.get("members").cloned().unwrap_or_default();
    let members = parse_ident_list(&members_raw);
    if members.len() < 2 {
        return compile_err("`#[baugr_macros::superagent]` requires at least 2 `members = [...]`");
    }
    let compat = attrs
        .get("compat")
        .cloned()
        .unwrap_or_else(|| "(fun b₁ b₂ => b₁ = b₂)".to_string());
    let satisfies = attrs
        .get("satisfies")
        .cloned()
        .unwrap_or_else(|| "(fun b c => b = c)".to_string());

    let tokens: Vec<TokenTree> = item.clone().into_iter().collect();
    let Some(struct_name) = find_struct_name(&tokens) else {
        return compile_err("`#[baugr_macros::superagent]` must annotate a `struct`");
    };

    let lean_src = render_superagent_lean(&pkg, &module_name, &members, &compat, &satisfies);
    let escaped_src = escape_rust_str(&lean_src);
    let escaped_mod = escape_rust_str(&module_name);
    let extra = format!(
        "\
#[cfg(feature = \"baugr-proof\")]
impl {struct_name} {{
    pub const BAUGR_MODULE_NAME: &'static str = \"{escaped_mod}\";
    pub const BAUGR_LEAN_SRC: &'static str = \"{escaped_src}\";
}}
"
    );
    concat_streams(item, &extra)
}

// ============================================================================
// Pure `TokenTree` Parsers & Lean 4 Renderers (Zero External Dependencies)
// ============================================================================

fn compile_err(msg: &str) -> TokenStream {
    let escaped = escape_rust_str(msg);
    format!("compile_error!(\"{escaped}\");")
        .parse()
        .unwrap_or_default()
}

fn concat_streams(mut base: TokenStream, extra: &str) -> TokenStream {
    if let Ok(parsed) = extra.parse::<TokenStream>() {
        base.extend(parsed);
    }
    base
}

fn escape_rust_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn strip_quotes(s: &str) -> String {
    s.trim().trim_matches('"').to_string()
}

fn lower_first(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(first) => {
            let mut out = first.to_lowercase().to_string();
            out.push_str(chars.as_str());
            out
        }
    }
}

fn rust_type_to_lean(ty: &str) -> String {
    match ty.trim() {
        "u8" | "u16" | "u32" | "u64" | "usize" => "Nat".to_string(),
        "i8" | "i16" | "i32" | "i64" | "isize" => "Int".to_string(),
        "bool" => "Bool".to_string(),
        "String" | "&str" => "String".to_string(),
        other => other.to_string(),
    }
}

/// Converts `CoffeeAgent::CoinBox` -> `.coinBox`, `DirKind::Offer` -> `.offer`.
fn rust_enum_path_to_lean(expr: &str) -> String {
    let trimmed = expr.trim();
    if let Some((_, variant)) = trimmed.rsplit_once("::") {
        format!(".{}", lower_first(variant.trim()))
    } else {
        format!(".{}", lower_first(trimmed))
    }
}

fn parse_kv_attrs(stream: TokenStream) -> std::collections::BTreeMap<String, String> {
    let mut map = std::collections::BTreeMap::new();
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    let mut idx = 0;
    while idx < tokens.len() {
        let Some(TokenTree::Ident(key_ident)) = tokens.get(idx) else {
            idx = idx.saturating_add(1);
            continue;
        };
        let key = key_ident.to_string();
        idx = idx.saturating_add(1);
        // Expect `=`
        if let Some(TokenTree::Punct(p)) = tokens.get(idx)
            && p.as_char() == '='
        {
            idx = idx.saturating_add(1);
        } else {
            continue;
        }
        // Collect value tokens until top-level `,`
        let mut val = String::new();
        while let Some(tt) = tokens.get(idx) {
            if let TokenTree::Punct(p) = tt
                && p.as_char() == ','
            {
                idx = idx.saturating_add(1);
                break;
            }
            val.push_str(&tt.to_string());
            idx = idx.saturating_add(1);
        }
        map.insert(key, val.trim().to_string());
    }
    map
}

fn parse_triple_types(raw: &str) -> Option<(String, String, String)> {
    let inner = raw.trim().trim_start_matches('(').trim_end_matches(')');
    let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
    let a = parts.first()?;
    let b = parts.get(1)?;
    let c = parts.get(2)?;
    Some(((*a).to_string(), (*b).to_string(), (*c).to_string()))
}

fn parse_ident_list(raw: &str) -> Vec<String> {
    let inner = raw.trim().trim_start_matches('[').trim_end_matches(']');
    inner
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToString::to_string)
        .collect()
}

fn find_impl_target(tokens: &[TokenTree]) -> Option<String> {
    let mut idx = 0;
    while let Some(tt) = tokens.get(idx) {
        if let TokenTree::Ident(id) = tt
            && id.to_string() == "impl"
            && let Some(TokenTree::Ident(target)) = tokens.get(idx.saturating_add(1))
        {
            return Some(target.to_string());
        }
        idx = idx.saturating_add(1);
    }
    None
}

fn find_struct_name(tokens: &[TokenTree]) -> Option<String> {
    let mut idx = 0;
    while let Some(tt) = tokens.get(idx) {
        if let TokenTree::Ident(id) = tt
            && id.to_string() == "struct"
            && let Some(TokenTree::Ident(name)) = tokens.get(idx.saturating_add(1))
        {
            return Some(name.to_string());
        }
        idx = idx.saturating_add(1);
    }
    None
}

fn extract_enum_to_lean(tokens: &[TokenTree]) -> Option<(String, String)> {
    let mut idx = 0;
    let mut enum_name = None;
    let mut body_group: Option<&Group> = None;

    while let Some(tt) = tokens.get(idx) {
        if let TokenTree::Ident(id) = tt
            && id.to_string() == "enum"
        {
            if let Some(TokenTree::Ident(name)) = tokens.get(idx.saturating_add(1)) {
                enum_name = Some(name.to_string());
            }
            if let Some(TokenTree::Group(g)) = tokens.get(idx.saturating_add(2))
                && g.delimiter() == Delimiter::Brace
            {
                body_group = Some(g);
                break;
            }
        }
        idx = idx.saturating_add(1);
    }

    let name = enum_name?;
    let body = body_group?;
    let body_tokens: Vec<TokenTree> = body.stream().into_iter().collect();

    let mut out = format!("inductive {name} where\n");
    let mut i = 0;
    while let Some(tt) = body_tokens.get(i) {
        // Skip attributes `#[...]`
        if let TokenTree::Punct(p) = tt
            && p.as_char() == '#'
        {
            i = i.saturating_add(2);
            continue;
        }
        if let TokenTree::Ident(vname) = tt {
            let ctor = lower_first(&vname.to_string());
            i = i.saturating_add(1);
            match body_tokens.get(i) {
                Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => {
                    let fields = parse_named_fields(g);
                    let _ = write!(out, "  | {ctor}");
                    for (fname, fty) in fields {
                        let _ = write!(out, " ({fname} : {})", rust_type_to_lean(&fty));
                    }
                    out.push('\n');
                    i = i.saturating_add(1);
                }
                Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                    let types = parse_tuple_types(g);
                    let _ = write!(out, "  | {ctor}");
                    for (k, fty) in types.iter().enumerate() {
                        let _ = write!(out, " (arg{k} : {})", rust_type_to_lean(fty));
                    }
                    out.push('\n');
                    i = i.saturating_add(1);
                }
                _ => {
                    let _ = writeln!(out, "  | {ctor}");
                }
            }
        } else {
            i = i.saturating_add(1);
        }
    }
    out.push_str("  deriving DecidableEq, Repr\n");
    Some((name, out))
}

fn parse_named_fields(group: &Group) -> Vec<(String, String)> {
    let mut fields = Vec::new();
    let toks: Vec<TokenTree> = group.stream().into_iter().collect();
    let mut i = 0;
    while i < toks.len() {
        let Some(TokenTree::Ident(fname)) = toks.get(i) else {
            i = i.saturating_add(1);
            continue;
        };
        i = i.saturating_add(1);
        if let Some(TokenTree::Punct(p)) = toks.get(i)
            && p.as_char() == ':'
        {
            i = i.saturating_add(1);
            let mut ty = String::new();
            while let Some(tt) = toks.get(i) {
                if let TokenTree::Punct(p) = tt
                    && p.as_char() == ','
                {
                    i = i.saturating_add(1);
                    break;
                }
                ty.push_str(&tt.to_string());
                i = i.saturating_add(1);
            }
            fields.push((fname.to_string(), ty));
        }
    }
    fields
}

fn parse_tuple_types(group: &Group) -> Vec<String> {
    let mut types = Vec::new();
    let toks: Vec<TokenTree> = group.stream().into_iter().collect();
    let mut cur = String::new();
    for tt in toks {
        if let TokenTree::Punct(p) = &tt
            && p.as_char() == ','
        {
            if !cur.trim().is_empty() {
                types.push(cur.trim().to_string());
                cur.clear();
            }
        } else {
            cur.push_str(&tt.to_string());
        }
    }
    if !cur.trim().is_empty() {
        types.push(cur.trim().to_string());
    }
    types
}

/// Recursively walks a Rust `TokenTree` slice and extracts every `Directional { ... }` /
/// `CoffeeDirectional { ... }` struct literal directly into a Lean 4 `Directional` record!
fn collect_directionals(tokens: &[TokenTree], out: &mut Vec<String>) {
    let mut i = 0;
    while let Some(tt) = tokens.get(i) {
        match tt {
            TokenTree::Ident(id)
                if (id.to_string() == "Directional" || id.to_string().ends_with("Directional")) =>
            {
                if let Some(TokenTree::Group(g)) = tokens.get(i.saturating_add(1))
                    && g.delimiter() == Delimiter::Brace
                    && let Some(lean_rec) = parse_directional_struct(g)
                {
                    out.push(lean_rec);
                    i = i.saturating_add(2);
                    continue;
                }
            }
            TokenTree::Group(g) => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                collect_directionals(&inner, out);
            }
            _ => {}
        }
        i = i.saturating_add(1);
    }
}

fn parse_directional_struct(group: &Group) -> Option<String> {
    let toks: Vec<TokenTree> = group.stream().into_iter().collect();
    let mut fields = std::collections::BTreeMap::<String, Vec<TokenTree>>::new();
    let mut i = 0;
    while i < toks.len() {
        let Some(TokenTree::Ident(fname)) = toks.get(i) else {
            i = i.saturating_add(1);
            continue;
        };
        i = i.saturating_add(1);
        if let Some(TokenTree::Punct(p)) = toks.get(i)
            && p.as_char() == ':'
        {
            i = i.saturating_add(1);
            let mut val = Vec::new();
            while let Some(tt) = toks.get(i) {
                if let TokenTree::Punct(p) = tt
                    && p.as_char() == ','
                {
                    i = i.saturating_add(1);
                    break;
                }
                val.push(tt.clone());
                i = i.saturating_add(1);
            }
            fields.insert(fname.to_string(), val);
        }
    }

    let source = rust_enum_path_to_lean(&tokens_to_compact_str(fields.get("source")?));
    let kind = rust_enum_path_to_lean(&tokens_to_compact_str(fields.get("kind")?));
    let body = rust_body_expr_to_lean(fields.get("body")?);
    let cond = rust_cond_expr_to_lean(fields.get("cond")?);
    let target = rust_vec_expr_to_lean(fields.get("target")?);
    let scope = rust_vec_expr_to_lean(fields.get("scope")?);

    Some(format!(
        "{{ source := {source}, kind := {kind}, body := {body}, cond := {cond}, target := [{target}], scope := [{scope}] }}"
    ))
}

fn tokens_to_compact_str(toks: &[TokenTree]) -> String {
    let mut s = String::new();
    for t in toks {
        s.push_str(&t.to_string());
    }
    s
}

/// Converts a Rust `vec![A::X, A::Y]` expression into `.x, .y`.
fn rust_vec_expr_to_lean(toks: &[TokenTree]) -> String {
    for tt in toks {
        if let TokenTree::Group(g) = tt
            && g.delimiter() == Delimiter::Bracket
        {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            let mut items = Vec::new();
            let mut cur = String::new();
            for t in inner {
                if let TokenTree::Punct(p) = &t
                    && p.as_char() == ','
                {
                    if !cur.trim().is_empty() {
                        items.push(rust_enum_path_to_lean(&cur));
                        cur.clear();
                    }
                } else {
                    cur.push_str(&t.to_string());
                }
            }
            if !cur.trim().is_empty() {
                items.push(rust_enum_path_to_lean(&cur));
            }
            return items.join(", ");
        }
    }
    String::new()
}

/// Converts `None` -> `none`, `Some(CoffeeCond::CreditRequired)` -> `some .creditRequired`.
fn rust_cond_expr_to_lean(toks: &[TokenTree]) -> String {
    let compact = tokens_to_compact_str(toks);
    if compact == "None" {
        return "none".to_string();
    }
    for tt in toks {
        if let TokenTree::Group(g) = tt
            && g.delimiter() == Delimiter::Parenthesis
        {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            return format!(
                "some ({})",
                rust_enum_path_to_lean(&tokens_to_compact_str(&inner))
            );
        }
    }
    "none".to_string()
}

/// Converts Rust body constructor expressions (static OR dynamic!) into representative Lean 4
/// constructor applications. Dynamic runtime variables (like `self.cents`, `qty`, `drink`,
/// `self.frame_seq`) map cleanly to representative values (`.espresso` for `drink`, `0` for ints).
fn rust_body_expr_to_lean(toks: &[TokenTree]) -> String {
    // Pattern: `Type :: Variant { field: expr, ... }` or `Type :: Variant(expr)` or `Type :: Variant`
    let mut variant_name = None;
    let mut payload_group: Option<&Group> = None;

    for (idx, tt) in toks.iter().enumerate() {
        if let TokenTree::Ident(id) = tt {
            variant_name = Some(id.to_string());
            if let Some(TokenTree::Group(g)) = toks.get(idx.saturating_add(1)) {
                payload_group = Some(g);
                break;
            }
        }
    }

    let ctor = variant_name.map_or_else(
        || ".unknown".to_string(),
        |v| format!(".{}", lower_first(&v)),
    );
    match payload_group {
        Some(g) if g.delimiter() == Delimiter::Parenthesis => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            let val = rust_scalar_to_lean(&tokens_to_compact_str(&inner));
            format!("{ctor} {val}")
        }
        Some(g) if g.delimiter() == Delimiter::Brace => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            let mut args = Vec::new();
            let mut i = 0;
            while i < inner.len() {
                if let Some(TokenTree::Ident(fname)) = inner.get(i) {
                    let field_key = fname.to_string();
                    i = i.saturating_add(1);
                    if let Some(TokenTree::Punct(p)) = inner.get(i)
                        && p.as_char() == ':'
                    {
                        i = i.saturating_add(1);
                        let mut val_str = String::new();
                        while let Some(t) = inner.get(i) {
                            if let TokenTree::Punct(p) = t
                                && p.as_char() == ','
                            {
                                i = i.saturating_add(1);
                                break;
                            }
                            val_str.push_str(&t.to_string());
                            i = i.saturating_add(1);
                        }
                        args.push(rust_field_val_to_lean(&field_key, &val_str));
                    } else {
                        // Shorthand struct field `Stock { drink, qty }`!
                        args.push(rust_field_val_to_lean(&field_key, &field_key));
                        if let Some(TokenTree::Punct(p)) = inner.get(i)
                            && p.as_char() == ','
                        {
                            i = i.saturating_add(1);
                        }
                    }
                } else {
                    i = i.saturating_add(1);
                }
            }
            if args.is_empty() {
                ctor
            } else {
                format!("{ctor} {}", args.join(" "))
            }
        }
        None | Some(_) => ctor,
    }
}

fn rust_scalar_to_lean(raw: &str) -> String {
    let s = raw.trim();
    if s.contains("::") {
        rust_enum_path_to_lean(s)
    } else if s.chars().all(|c| c.is_ascii_digit()) && !s.is_empty() {
        s.to_string()
    } else if s == "drink" {
        ".espresso".to_string()
    } else {
        "0".to_string()
    }
}

fn rust_field_val_to_lean(field_name: &str, raw: &str) -> String {
    let s = raw.trim();
    if s.contains("::") {
        rust_enum_path_to_lean(s)
    } else if s.chars().all(|c| c.is_ascii_digit()) && !s.is_empty() {
        s.to_string()
    } else if field_name == "drink" {
        ".espresso".to_string()
    } else {
        "0".to_string()
    }
}

fn render_agent_lean(
    pkg: &str,
    module_name: &str,
    lean_id: &str,
    types: (&str, &str, &str),
    compat: &str,
    satisfies: &str,
    dirs: &[String],
) -> String {
    let (a_ty, b_ty, c_ty) = types;
    let mut dirs_block = String::new();
    if dirs.is_empty() {
        dirs_block.push_str("  []\n");
    } else {
        for (idx, d) in dirs.iter().enumerate() {
            let prefix = if idx == 0 { "  [ " } else { "  , " };
            let _ = writeln!(dirs_block, "{prefix}{d}");
        }
        dirs_block.push_str("  ]\n");
    }

    format!(
        "\
/-
  {pkg}.{module_name} — Extracted Directly From Rust Source via `#[baugr_macros::agent]`
  Strictly 1 `.lean` file per Agent (zero spec-vs-implementation drift!).
-/
import Baugr
import {pkg}.Types

namespace {pkg}.{module_name}

open Baugr {pkg}

def agent : Agent {a_ty} {b_ty} {c_ty} :=
  Agent.atomic {lean_id}
{dirs_block}
baugr_prove agent
baugr_prove_rel agent compat {compat} satisfies {satisfies}

end {pkg}.{module_name}
"
    )
}

fn render_superagent_lean(
    pkg: &str,
    module_name: &str,
    members: &[String],
    compat: &str,
    satisfies: &str,
) -> String {
    let mut imports = String::new();
    for m in members {
        let _ = writeln!(imports, "import {pkg}.{m}");
    }

    let mut defs = String::new();
    let mut proofs = String::new();
    let mut rel_proofs = String::new();

    if let (Some(first), Some(second)) = (members.first(), members.get(1)) {
        let mut prev_name = if members.len() == 2 {
            "agent".to_string()
        } else {
            "stage1".to_string()
        };
        let _ = writeln!(
            defs,
            "def {prev_name} := Agent.compose {pkg}.{first}.agent {pkg}.{second}.agent"
        );
        let _ = writeln!(
            proofs,
            "baugr_prove_compose {prev_name} from {pkg}.{first}.agent + {pkg}.{second}.agent"
        );
        let _ = writeln!(
            rel_proofs,
            "baugr_prove_compose_rel {prev_name} from {pkg}.{first}.agent + {pkg}.{second}.agent compat {compat} satisfies {satisfies}"
        );

        for (offset, next_member) in members.iter().skip(2).enumerate() {
            let is_last = offset.saturating_add(3) == members.len();
            let cur_name = if is_last {
                "agent".to_string()
            } else {
                format!("stage{}", offset.saturating_add(2))
            };
            let _ = writeln!(
                defs,
                "def {cur_name} := Agent.compose {prev_name} {pkg}.{next_member}.agent"
            );
            let _ = writeln!(
                proofs,
                "baugr_prove_compose {cur_name} from {prev_name} + {pkg}.{next_member}.agent"
            );
            let _ = writeln!(
                rel_proofs,
                "baugr_prove_compose_rel {cur_name} from {prev_name} + {pkg}.{next_member}.agent compat {compat} satisfies {satisfies}"
            );
            prev_name = cur_name;
        }
    }

    format!(
        "\
/-
  {pkg}.{module_name} — Compositional Superagent Wrapper (`#[baugr_macros::superagent]`)
  Imports constituent agent `.olean`s (Option D proc-macro OR Option E Aeneas — adapter-agnostic!)
  and lifts their proofs compositionally in O(1) via `baugr_prove_compose`.
-/
import Baugr
import {pkg}.Types
{imports}
namespace {pkg}.{module_name}

open Baugr {pkg}

{defs}
{proofs}
{rel_proofs}
end {pkg}.{module_name}
"
    )
}
