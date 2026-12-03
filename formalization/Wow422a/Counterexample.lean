module

public import Wow422a.Tables
public import Mathlib.Tactic.NormNum

/-!
# The Fano counterexample to WOWII #422a and Conjectures 2.3 and 2.4

Main results: `indepDominationNumber fanoGraph = 3`,
`(fanoGraph.induce (maxDegreeVertices fanoGraph)ᶜ).indepNum = 2`,
`(fanoGraph.induce (maxDegreeVertices fanoGraph)).edgeSet.ncard = 0`, and the
negations of the three universal conjecture statements.
-/

@[expose] public section

open SimpleGraph Finset

namespace Wow422a

/-! ### Semantics of the independent domination number -/

section General

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A maximum independent set is an independent dominating set, so independent
dominating sets exist in every finite graph. -/
theorem exists_isIndependentDominating :
    ∃ D : Finset V, IsIndependentDominating G (D : Set V) := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨s, hs.isIndepSet, fun v hv => ?_⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hind : G.IsIndepSet ((insert v s : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact fun h => hno b hb h
    · exact fun h => hno a ha h.symm
    · exact hs.isIndepSet ha hb hab
  have := hind.card_le_indepNum
  rw [card_insert_of_notMem (by simpa using hv), hs.card_eq] at this
  omega

/-- `i(G)` is attained by an independent dominating set. -/
theorem exists_isIndependentDominating_card_eq :
    ∃ D : Finset V, IsIndependentDominating G (D : Set V) ∧ D.card = indepDominationNumber G := by
  obtain ⟨D, hD⟩ := exists_isIndependentDominating G
  exact Nat.sInf_mem (s := {n | ∃ D : Finset V, IsIndependentDominating G (D : Set V) ∧ D.card = n})
    ⟨D.card, D, hD, rfl⟩

omit [Fintype V] in
/-- Every independent dominating set has at least `i(G)` vertices. -/
theorem indepDominationNumber_le_card {D : Finset V} (hD : IsIndependentDominating G (D : Set V)) :
    indepDominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

theorem maxDeg_eq [DecidableRel G.Adj] : maxDeg G = G.maxDegree := by
  unfold maxDeg
  congr

theorem mem_maxDegreeVertices [DecidableRel G.Adj] {v : V} :
    v ∈ maxDegreeVertices G ↔ G.degree v = G.maxDegree := by
  unfold maxDegreeVertices
  rw [maxDeg_eq, Set.mem_ofPred_eq]
  constructor <;> intro h <;> convert h using 2

end General

/-! ### Degrees and connectivity of the counterexample -/

theorem fanoGraph_adj {u v : Fin 63} : fanoGraph.Adj u v ↔ fanoAdj u v := Iff.rfl

theorem degree_fanoGraph (v : Fin 63) :
    fanoGraph.degree v = if v.val < 7 then 32 else 31 := by
  rw [← card_neighborFinset_eq_degree, ← fano_degree_table v]
  congr 1
  ext w
  simp [mem_neighborFinset, fanoGraph_adj]

theorem maxDeg_fanoGraph : maxDeg fanoGraph = 32 := by
  rw [maxDeg_eq]
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro v
    rw [degree_fanoGraph]
    split <;> omega
  · simpa [degree_fanoGraph] using degree_le_maxDegree fanoGraph (0 : Fin 63)

theorem maxDegreeVertices_fanoGraph : maxDegreeVertices fanoGraph = {v | v.val < 7} := by
  ext v
  rw [mem_maxDegreeVertices, ← maxDeg_eq, maxDeg_fanoGraph, degree_fanoGraph, Set.mem_ofPred_eq]
  split <;> simp_all

theorem maxDegreeVertices_ncard : (maxDegreeVertices fanoGraph).ncard = 7 := by
  rw [maxDegreeVertices_fanoGraph, Set.ncard_eq_toFinset_card']
  decide +kernel

theorem fanoGraph_connected : fanoGraph.Connected := by
  have hr : ∀ v, fanoGraph.Reachable 7 v := by
    intro v
    rcases near_seven v with rfl | h | ⟨w, h1, h2⟩
    · rfl
    · exact Adj.reachable (G := fanoGraph) h
    · exact (Adj.reachable (G := fanoGraph) h1).trans (Adj.reachable (G := fanoGraph) h2)
  exact Connected.mk fun u v => (hr u).symm.trans (hr v)

theorem fanoGraph_card_vertices : Fintype.card (Fin 63) = 63 := Fintype.card_fin 63

theorem fanoGraph_edgeSet_ncard : fanoGraph.edgeSet.ncard = 980 := by
  have h := sum_degrees_eq_twice_card_edges fanoGraph
  rw [Finset.sum_congr rfl fun v _ => degree_fanoGraph v, degree_sum_table] at h
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-! ### The maximum-degree set and the independence number outside it -/

theorem maxDegreeVertices_isIndepSet : fanoGraph.IsIndepSet (maxDegreeVertices fanoGraph) := by
  rw [maxDegreeVertices_fanoGraph]
  intro u hu v hv _ h
  simp only [Set.mem_ofPred_eq] at hu hv
  rcases h with ⟨_, h | h | h⟩ <;> omega

theorem induce_maxDegreeVertices_edgeSet_ncard :
    (fanoGraph.induce (maxDegreeVertices fanoGraph)).edgeSet.ncard = 0 := by
  have hbot : fanoGraph.induce (maxDegreeVertices fanoGraph) = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro h
    exact maxDegreeVertices_isIndepSet u.2 v.2 (fanoGraph.ne_of_adj h) h
  rw [hbot, edgeSet_bot, Set.ncard_empty]

theorem seven_le_of_mem_compl {v : Fin 63} (hv : v ∈ (maxDegreeVertices fanoGraph)ᶜ) :
    7 ≤ v.val := by
  rw [maxDegreeVertices_fanoGraph] at hv
  simpa using hv

theorem indepNum_outside_maxDegreeVertices :
    (fanoGraph.induce (maxDegreeVertices fanoGraph)ᶜ).indepNum = 2 := by
  apply le_antisymm
  · -- At most one vertex of an independent set lies in each of the two cliques.
    obtain ⟨s, hs⟩ := (fanoGraph.induce (maxDegreeVertices fanoGraph)ᶜ).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have := card_le_card_of_injOn (s := s) (t := (univ : Finset (Fin 2)))
      (fun v => (⟨sideOf v.1.val, side_lt_two v.1⟩ : Fin 2)) (fun _ _ => mem_univ _) ?_
    · simpa using this
    intro u hu v hv heq
    by_contra hne
    have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    exact hs.isIndepSet hu hv hne
      (same_side_adj u.1 v.1 (seven_le_of_mem_compl u.2) (seven_le_of_mem_compl v.2) hne'
        (Fin.mk.inj_iff.mp heq))
  · have h7 : (7 : Fin 63) ∈ (maxDegreeVertices fanoGraph)ᶜ := by
      rw [maxDegreeVertices_fanoGraph]; simp
    have h35 : (35 : Fin 63) ∈ (maxDegreeVertices fanoGraph)ᶜ := by
      rw [maxDegreeVertices_fanoGraph]; simp
    have hind : (fanoGraph.induce (maxDegreeVertices fanoGraph)ᶜ).IsIndepSet
        (({⟨7, h7⟩, ⟨35, h35⟩} : Finset ↥(maxDegreeVertices fanoGraph)ᶜ) : Set ↥(maxDegreeVertices fanoGraph)ᶜ) := by
      intro u hu v hv hne
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact (by decide : ¬ fanoAdj 7 35)
      · exact (by decide : ¬ fanoAdj 35 7)
      · exact absurd rfl hne
    have := hind.card_le_indepNum
    rwa [card_pair (fun h => by simp at h)] at this

/-! ### The independent domination number -/

theorem isIndependentDominating_witness :
    IsIndependentDominating fanoGraph (({1, 7, 39} : Finset (Fin 63)) : Set (Fin 63)) := by
  obtain ⟨h1, h2⟩ := witness_independent_dominating
  refine ⟨fun u hu v hv _ => h1 u hu v hv, fun v hv => ?_⟩
  obtain ⟨w, hw, h⟩ := h2 v hv
  exact ⟨w, hw, h⟩

theorem exists_subset_pair {D : Finset (Fin 63)} (h : D.card ≤ 2) : ∃ a b, D ⊆ {a, b} := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h | h
    · exact ⟨0, 0, by simp [card_eq_zero.mp (by omega : D.card = 0)]⟩
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h
      exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h
    exact ⟨a, b, subset_rfl⟩

/-- No set of at most two vertices dominates `fanoGraph` (independence is not
even needed): `undominated a b` is a vertex outside `{a, b}` adjacent to neither. -/
theorem three_le_card_of_isIndependentDominating {D : Finset (Fin 63)}
    (hD : IsIndependentDominating fanoGraph (D : Set (Fin 63))) : 3 ≤ D.card := by
  by_contra hlt
  obtain ⟨a, b, hab⟩ := exists_subset_pair (by omega : D.card ≤ 2)
  obtain ⟨h1, h2, h3, h4⟩ := undominated_spec a b
  have hnot : undominated a b ∉ (D : Set (Fin 63)) := fun h => by
    have := hab (mem_coe.mp h)
    simp only [mem_insert, mem_singleton] at this
    tauto
  obtain ⟨w, hw, hadj⟩ := hD.2 _ hnot
  have := hab (mem_coe.mp hw)
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  exacts [h3 hadj, h4 hadj]

theorem indepDominationNumber_fanoGraph : indepDominationNumber fanoGraph = 3 := by
  apply le_antisymm
  · simpa using indepDominationNumber_le_card fanoGraph isIndependentDominating_witness
  · obtain ⟨D, hD, hcard⟩ := exists_isIndependentDominating_card_eq fanoGraph
    rw [← hcard]
    exact three_le_card_of_isIndependentDominating hD

/-! ### Refutations -/

/-- Written on the Wall II, Conjecture 422a, is false. -/
theorem not_conjecture422a :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → 3 < Fintype.card V →
      indepDominationNumber G ≤
        (G.induce (maxDegreeVertices G)ᶜ).indepNum +
          2 * ((G.induce (maxDegreeVertices G)).edgeSet.ncard / 3) := by
  intro h
  have := h (Fin 63) fanoGraph fanoGraph_connected (by simp)
  rw [indepDominationNumber_fanoGraph, indepNum_outside_maxDegreeVertices,
    induce_maxDegreeVertices_edgeSet_ncard] at this
  omega

/-- DeLaViña–Pepper–Waller (2011), Conjecture 2.3, is false. -/
theorem not_conjecture2_3 :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (indepDominationNumber G : ℚ) ≤
        (G.induce (maxDegreeVertices G)ᶜ).indepNum +
          2 / 3 * ((G.induce (maxDegreeVertices G)).edgeSet.ncard : ℚ) := by
  intro h
  have := h (Fin 63) fanoGraph
  rw [indepDominationNumber_fanoGraph, indepNum_outside_maxDegreeVertices,
    induce_maxDegreeVertices_edgeSet_ncard] at this
  norm_num at this

/-- DeLaViña–Pepper–Waller (2011), Conjecture 2.4, is false. -/
theorem not_conjecture2_4 :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsIndepSet (maxDegreeVertices G) →
      indepDominationNumber G ≤ (G.induce (maxDegreeVertices G)ᶜ).indepNum := by
  intro h
  have := h (Fin 63) fanoGraph maxDegreeVertices_isIndepSet
  rw [indepDominationNumber_fanoGraph, indepNum_outside_maxDegreeVertices] at this
  omega

end Wow422a
