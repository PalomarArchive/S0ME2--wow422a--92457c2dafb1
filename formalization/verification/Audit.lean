module

public import Wow422a
public import Lean.Elab.Command

/-! Checked axiom audit for the complete historical 33-theorem inventory.
Run from `formalization/` with `lake env lean verification/Audit.lean`. -/

open Lean Elab Command

private meta def auditedTheorems : Array Name := #[
  `Wow422a.degree_fanoGraph,
  `Wow422a.degree_sum_table,
  `Wow422a.exists_isIndependentDominating,
  `Wow422a.exists_isIndependentDominating_card_eq,
  `Wow422a.exists_subset_pair,
  `Wow422a.fanoGraph_adj,
  `Wow422a.fanoGraph_card_vertices,
  `Wow422a.fanoGraph_connected,
  `Wow422a.fanoGraph_edgeSet_ncard,
  `Wow422a.fano_degree_table,
  `Wow422a.fano_lines_incidence,
  `Wow422a.fano_lines_meet,
  `Wow422a.indepDominationNumber_fanoGraph,
  `Wow422a.indepDominationNumber_le_card,
  `Wow422a.indepNum_outside_maxDegreeVertices,
  `Wow422a.induce_maxDegreeVertices_edgeSet_ncard,
  `Wow422a.isIndependentDominating_witness,
  `Wow422a.maxDeg_eq,
  `Wow422a.maxDeg_fanoGraph,
  `Wow422a.maxDegreeVertices_fanoGraph,
  `Wow422a.maxDegreeVertices_isIndepSet,
  `Wow422a.maxDegreeVertices_ncard,
  `Wow422a.mem_maxDegreeVertices,
  `Wow422a.near_seven,
  `Wow422a.not_conjecture2_3,
  `Wow422a.not_conjecture2_4,
  `Wow422a.not_conjecture422a,
  `Wow422a.same_side_adj,
  `Wow422a.seven_le_of_mem_compl,
  `Wow422a.side_lt_two,
  `Wow422a.three_le_card_of_isIndependentDominating,
  `Wow422a.undominated_spec,
  `Wow422a.witness_independent_dominating
]

elab "#audit_wow422a" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  if auditedTheorems.isEmpty then throwError "empty theorem audit inventory"
  let mut bad : Nat := 0
  for n in auditedTheorems do
    match env.find? n with
    | none =>
      bad := bad + 1
      logError m!"missing or inaccessible theorem: {n}"
    | some _ =>
      let axs ← liftCoreM <| Lean.collectAxioms n
      let axs := axs.qsort (·.toString < ·.toString)
      let unexpected := axs.filter (!allowed.contains ·)
      if !unexpected.isEmpty then
        bad := bad + 1
        logError m!"{n}: unauthorized axioms {unexpected}"
      else
        logInfo m!"{n}: {axs.toList}"
  logInfo m!"theorems audited: {auditedTheorems.size}; disallowed or missing: {bad}"
  if bad > 0 then throwError "axiom audit failed"

#audit_wow422a
