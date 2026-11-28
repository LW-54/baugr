(() => {
  const STEP_TITLES = {
    "01": "01 · Atom",
    "02": "02 · + Needs −",
    "03": "03 · UI Agent",
    "04": "04 · Local α",
    "05": "05 · +b | −c",
    "06": "06 · Opaque Wall",
    "07": "07 · Scope",
    "08": "08 · Microgrid",
    "09": "09 · Spacetime",
    "10": "10 · Sandbox",
  };

  const paperPane = document.getElementById("paper-pane");
  const paperContent = document.getElementById("paper-content");
  const studioPane = document.getElementById("studio-pane");
  const studioFrame = document.getElementById("studio-frame");
  const splitter = document.getElementById("splitter");
  const stepPill = document.getElementById("active-step-pill");
  const syncToggle = document.getElementById("sync-toggle");
  const modeButtons = Array.from(document.querySelectorAll(".mode-btn"));

  let syncEnabled = true;
  let currentStep = parseHashStep() || "01";
  let studioReady = false;
  let pendingCommand = null;
  let suppressScrollSyncUntil = 0;

  function normalizeStep(raw) {
    if (!raw) return null;
    const cleaned = String(raw).replace(/^#?step-/, "").trim();
    const num = Number.parseInt(cleaned, 10);
    if (!Number.isFinite(num) || num < 1 || num > 10) return null;
    return String(num).padStart(2, "0");
  }

  function parseHashStep() {
    return normalizeStep(window.location.hash);
  }

  function setMode(mode) {
    const narrow = window.innerWidth <= 960;
    const effective = narrow && mode === "split" ? "paper" : mode;
    document.body.dataset.mode = effective;
    for (const btn of modeButtons) {
      const isAct = btn.dataset.mode === effective;
      btn.classList.toggle("active", isAct);
      btn.setAttribute("aria-selected", String(isAct));
    }
  }

  function highlightStep(step) {
    currentStep = step;
    if (stepPill) {
      stepPill.textContent = "Step " + (STEP_TITLES[step] || step);
    }
    const sections = paperContent.querySelectorAll(".paper-step");
    for (const sec of sections) {
      sec.classList.toggle("active-step", sec.dataset.step === step);
    }
    try {
      window.history.replaceState(null, "", "#step-" + step);
    } catch {
      // Ignore history errors on file:// preview
    }
  }

  function sendToStudio(step, preset) {
    const msg = { type: "baugr:goto", step, preset: preset || "" };
    if (studioReady && studioFrame.contentWindow) {
      studioFrame.contentWindow.postMessage(msg, "*");
    } else {
      pendingCommand = msg;
    }
  }

  function flashStudio() {
    studioPane.classList.add("flash");
    setTimeout(() => studioPane.classList.remove("flash"), 380);
  }

  function scrollPaperTo(step) {
    const target = document.getElementById("step-" + step);
    if (!target) return;
    suppressScrollSyncUntil = Date.now() + 750;
    target.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  // Mount single live GPUI WebAssembly canvas with initial step from URL hash
  studioFrame.addEventListener("load", () => {
    studioReady = true;
    if (pendingCommand) {
      studioFrame.contentWindow.postMessage(pendingCommand, "*");
      pendingCommand = null;
    }
  });
  studioFrame.src = "./studio/index.html?embedded=1&step=" + encodeURIComponent(currentStep);

  // Mode buttons
  for (const btn of modeButtons) {
    btn.addEventListener("click", () => setMode(btn.dataset.mode));
  }
  setMode(window.innerWidth <= 960 ? "paper" : "split");

  // Sync toggle
  syncToggle.addEventListener("click", () => {
    syncEnabled = !syncEnabled;
    syncToggle.classList.toggle("active", syncEnabled);
    syncToggle.setAttribute("aria-pressed", String(syncEnabled));
  });

  // Draggable vertical splitter
  let dragging = false;
  splitter.addEventListener("pointerdown", (ev) => {
    dragging = true;
    document.body.classList.add("resizing");
    splitter.setPointerCapture(ev.pointerId);
  });
  splitter.addEventListener("pointermove", (ev) => {
    if (!dragging) return;
    const pct = Math.max(28, Math.min(68, (ev.clientX / window.innerWidth) * 100));
    document.documentElement.style.setProperty("--paper-width", pct.toFixed(2) + "%");
  });
  const stopDrag = () => {
    if (!dragging) return;
    dragging = false;
    document.body.classList.remove("resizing");
  };
  splitter.addEventListener("pointerup", stopDrag);
  splitter.addEventListener("pointercancel", stopDrag);

  // Reverse bridge: messages from GPUI WebAssembly studio -> Paper
  window.addEventListener("message", (ev) => {
    const data = ev.data;
    if (!data || typeof data !== "object") return;
    const step = normalizeStep(data.step);
    if (!step) return;

    if (data.type === "baugr:step-changed") {
      highlightStep(step);
      if (syncEnabled) {
        scrollPaperTo(step);
      }
    } else if (data.type === "baugr:focus-paper") {
      if (document.body.dataset.mode === "studio") {
        setMode(window.innerWidth <= 960 ? "paper" : "split");
      }
      highlightStep(step);
      scrollPaperTo(step);
    }
  });

  // Hash navigation (e.g., clicking links from baugr.pdf)
  window.addEventListener("hashchange", () => {
    const step = parseHashStep();
    if (!step) return;
    highlightStep(step);
    scrollPaperTo(step);
    sendToStudio(step, "default");
  });

  // Load Typst-generated paper.html and wire IntersectionObserver + counterfactual buttons
  async function loadPaper() {
    try {
      const resp = await fetch("./paper.html");
      if (!resp.ok) throw new Error("HTTP " + resp.status);
      const htmlText = await resp.text();
      const doc = new DOMParser().parseFromString(htmlText, "text/html");

      // Preserve Typst's native MathML alignment stylesheet once
      const mathStyle = doc.querySelector("head style");
      if (mathStyle) {
        const styleEl = document.createElement("style");
        styleEl.textContent = mathStyle.textContent;
        document.head.appendChild(styleEl);
      }

      paperContent.innerHTML = doc.body.innerHTML;

      // Wire every inline counterfactual button & section sync button
      const buttons = paperContent.querySelectorAll("button[data-step]");
      for (const btn of buttons) {
        btn.addEventListener("click", () => {
          const step = normalizeStep(btn.dataset.step);
          if (!step) return;
          const preset = btn.dataset.preset || "default";
          if (document.body.dataset.mode === "paper") {
            setMode(window.innerWidth <= 960 ? "studio" : "split");
          }
          highlightStep(step);
          sendToStudio(step, preset);
          flashStudio();
        });
      }

      // Wire Scroll-Spy IntersectionObserver (Paper scroll -> GPUI canvas)
      const sections = Array.from(paperContent.querySelectorAll(".paper-step"));
      let debounceTimer = null;
      const io = new IntersectionObserver(
        (entries) => {
          if (!syncEnabled || Date.now() < suppressScrollSyncUntil) return;
          const visible = entries
            .filter((e) => e.isIntersecting)
            .sort((a, b) => a.boundingClientRect.top - b.boundingClientRect.top);
          if (visible.length === 0) return;
          const step = normalizeStep(visible[0].target.dataset.step);
          if (!step || step === currentStep) return;
          clearTimeout(debounceTimer);
          debounceTimer = setTimeout(() => {
            if (!syncEnabled || Date.now() < suppressScrollSyncUntil) return;
            highlightStep(step);
            sendToStudio(step, "default");
          }, 140);
        },
        {
          root: paperPane,
          rootMargin: "-12% 0px -65% 0px",
          threshold: 0,
        }
      );
      for (const sec of sections) {
        io.observe(sec);
      }

      highlightStep(currentStep);
      if (parseHashStep()) {
        scrollPaperTo(currentStep);
      }
    } catch (err) {
      paperContent.innerHTML =
        '<div class="paper-loading">Could not load interactive paper HTML (' +
        String(err) +
        '). You can read the <a href="./baugr.pdf">PDF edition</a> directly.</div>';
    }
  }

  loadPaper();
})();
