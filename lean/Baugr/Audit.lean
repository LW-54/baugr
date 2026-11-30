/-
  Baugr.Audit — Mechanical Zero-`sorryAx` Axiom Audit across EVERY Theorem in `Baugr.Kernel`
-/
import Baugr.Kernel

-- Baugr.Core
#print axioms Baugr.DirKind.isOppositePromise_symm
#print axioms Baugr.DirKind.isOppositePromise_irrefl
#print axioms Baugr.DirKind.isOppositePromise_impose_left
#print axioms Baugr.DirKind.isOppositePromise_impose_right
#print axioms Baugr.DirKind.isOppositePromise_both_promise
#print axioms Baugr.Directional.mapId_id
#print axioms Baugr.Directional.mapId_comp
#print axioms Baugr.Directional.mapId_preserves_selfScoped
#print axioms Baugr.Directional.mapId_preserves_cooperativeScope
#print axioms Baugr.Directional.cooperativeScope_implies_selfScoped
#print axioms Baugr.Directional.cooperativeScope_not_hiddenTarget
#print axioms Baugr.mem_fragmentsFor
#print axioms Baugr.Agent.mapId_id
#print axioms Baugr.Agent.mapId_comp
#print axioms Baugr.Agent.mapId_preserves_allSelfScoped
#print axioms Baugr.Agent.mapId_preserves_nonImpersonating
#print axioms Baugr.Agent.mapId_preserves_promiseOnly

-- Baugr.Compose
#print axioms Baugr.Agent.compose_empty_left
#print axioms Baugr.Agent.compose_empty_right
#print axioms Baugr.Agent.compose_assoc
#print axioms Baugr.Agent.mem_members_compose
#print axioms Baugr.Agent.mem_dirs_compose
#print axioms Baugr.Agent.compose_members_comm
#print axioms Baugr.Agent.compose_dirs_comm
#print axioms Baugr.Agent.mapId_compose
#print axioms Baugr.Agent.viewOf_compose
#print axioms Baugr.Agent.compose_allSelfScoped_iff
#print axioms Baugr.Agent.compose_allCooperativeScope_iff
#print axioms Baugr.Agent.compose_promiseOnly_iff
#print axioms Baugr.Agent.compose_nonImpersonating
#print axioms Baugr.Agent.compose_nonImpersonating_disjoint_iff
#print axioms Baugr.Agent.compose_closedTargets_of_closed

-- Baugr.Autonomy
#print axioms Baugr.fragmentsFor_cons_out_of_scope
#print axioms Baugr.viewOf_compose_out_of_scope
#print axioms Baugr.nonInterfering_of_layers
#print axioms Baugr.fullAutonomy_nonInterfering
#print axioms Baugr.scopeLocalRead_surprise_inert
#print axioms Baugr.localStep_fullAutonomy
#print axioms Baugr.inert_fullAutonomy
#print axioms Baugr.inert_ignores_imposition
#print axioms Baugr.multiStep_preserves_env
#print axioms Baugr.multiStepWithout_preserves_private_state

-- Baugr.Binding
#print axioms Baugr.complementaryPair_symm
#print axioms Baugr.complementaryPair_irrefl
#print axioms Baugr.same_polarity_no_binding
#print axioms Baugr.imposition_never_binds_left
#print axioms Baugr.imposition_never_binds_right
#print axioms Baugr.untargeted_no_binding
#print axioms Baugr.out_of_scope_no_binding
#print axioms Baugr.observerPerceivesBinding_in_view
#print axioms Baugr.offerAcceptPair_is_complementary
#print axioms Baugr.mapId_preserves_complementaryPair
#print axioms Baugr.hasBinding_compose_left
#print axioms Baugr.hasBinding_compose_right
#print axioms Baugr.binding_is_emergent

-- Baugr.Conditional
#print axioms Baugr.unconditional_isQuenched
#print axioms Baugr.unconditional_completeInfo
#print axioms Baugr.solo_conditional_nullPotent
#print axioms Baugr.isQuenched_compose_left
#print axioms Baugr.isQuenched_compose_right
#print axioms Baugr.compose_allQuenched
#print axioms Baugr.compose_completeInfo
#print axioms Baugr.assisted_quenching_is_emergent

-- Baugr.Valency
#print axioms Baugr.imposition_bindingDegree_zero
#print axioms Baugr.bindingDegree_compose
#print axioms Baugr.withinValency_compose
#print axioms Baugr.isSaturated_compose_left
#print axioms Baugr.isOverCommitted_iff_not_withinValency

-- Baugr.CoarseGrain
#print axioms Baugr.interior_iff_not_exterior
#print axioms Baugr.reduction_law_partition
#print axioms Baugr.coarseGrain_dirs_eq_map_exterior
#print axioms Baugr.coarseGrain_compose
#print axioms Baugr.coarseGrain_preserves_allSelfScoped
#print axioms Baugr.coarseGrain_preserves_allCooperativeScope
#print axioms Baugr.coarseGrain_preserves_nonImpersonating
#print axioms Baugr.coarseGrain_preserves_promiseOnly
#print axioms Baugr.coarseGrain_comp

-- Baugr.Trace
#print axioms Baugr.TraceAction.mapId_id
#print axioms Baugr.TraceAction.mapId_comp
#print axioms Baugr.TraceEvent.mapId_id
#print axioms Baugr.TraceEvent.mapId_comp
#print axioms Baugr.activeAfter_append
#print axioms Baugr.traceCausalActiveAux_append
#print axioms Baugr.traceCausalActiveAux_implies_scopeLocal
#print axioms Baugr.traceCausalActive_implies_scopeLocal
#print axioms Baugr.traceNonImpersonating_append_iff
#print axioms Baugr.traceSelfScoped_append_iff
#print axioms Baugr.traceCooperativeScope_append_iff
#print axioms Baugr.traceScopeLocal_append_iff
#print axioms Baugr.tracePromiseOnly_append_iff
#print axioms Baugr.traceWithinEnvelope_implies_selfScoped
#print axioms Baugr.traceWithinEnvelope_implies_cooperativeScope
#print axioms Baugr.traceWithinEnvelope_implies_promiseOnly
#print axioms Baugr.agent_allSelfScoped_implies_trace
#print axioms Baugr.agent_allCooperativeScope_implies_trace
#print axioms Baugr.agent_promiseOnly_implies_trace
#print axioms Baugr.agent_nonImpersonating_implies_trace_emitters_in_members
#print axioms Baugr.activeAfter_preserves
#print axioms Baugr.snapshotAgent_allSelfScoped
