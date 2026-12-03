module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Challenge: a Fano-plane counterexample to WOWII #422a

Written on the Wall II, Conjecture 422a (Graffiti.pc, 8 Dec 2010): for every
connected graph `G` on `n > 3` vertices, with `M` the set of maximum-degree
vertices, `i(G) ≤ α(G[V - M]) + 2⌊m(G[M])/3⌋`.  DeLaViña, Pepper and Waller,
*Graffiti.pc on the independent-domination number of a graph*, Congr. Numer.
209 (2011) 17–25, state it as Conjecture 2.3 with the rational coefficient
`2/3 · m(G[M])` for every graph, and as Conjecture 2.4 (`M` independent implies
`i(G) ≤ α(G[V - M])`).  All three statements are refuted below by one explicit
connected graph on 63 vertices.

The definitions are identical to `Wow422a/Defs.lean`.

* `maxDeg G` is Mathlib's `SimpleGraph.maxDegree` (Δ(G)).
* `maxDegreeVertices G` is the set `M` of vertices whose degree equals Δ(G).
* `G.induce S` is Mathlib's induced subgraph `G[S]`; `indepNum` is Mathlib's
  independence number (maximum, not maximal, independent set size) and
  `edgeSet.ncard` counts unordered edges.
* `indepDominationNumber G` is the minimum cardinality of a set that is
  independent and dominating (every vertex outside the set has a neighbour in
  it; this is ordinary, not total, domination).
* `fanoGraph` is the explicit 63-vertex counterexample.
-/

@[expose] public section

open SimpleGraph

namespace Wow422a

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The maximum degree Δ(G), i.e. Mathlib's `SimpleGraph.maxDegree`. -/
noncomputable def maxDeg : ℕ := by
  classical exact G.maxDegree

/-- The set `M` of vertices of maximum degree. -/
noncomputable def maxDegreeVertices : Set V := by
  classical exact {v | G.degree v = maxDeg G}

/-- An independent dominating set: no two members are adjacent, and every vertex
outside the set has a neighbour in the set. -/
def IsIndependentDominating (D : Set V) : Prop :=
  G.IsIndepSet D ∧ ∀ v, v ∉ D → ∃ w ∈ D, G.Adj v w

/-- The independent domination number `i(G)`: the minimum cardinality of an
independent dominating set. -/
noncomputable def indepDominationNumber : ℕ :=
  sInf {n | ∃ D : Finset V, IsIndependentDominating G (D : Set V) ∧ D.card = n}

/-- The seven lines `L₀, …, L₆` of the Fano plane on the points `0, …, 6`. -/
def fanoLines : List (List ℕ) :=
  [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]

/-- Clique side of a vertex `v ≥ 7`: `0` for vertices `7–34`, `1` for `35–62`. -/
def sideOf (v : ℕ) : ℕ := (v - 7) / 28

/-- Fano line associated with a clique vertex `v ≥ 7` (four copies per line). -/
def lineOf (v : ℕ) : ℕ := ((v - 7) % 28) / 4

/-- Adjacency of the counterexample. Vertices `0–6` are the Fano points and
`7–62` form two cliques of order 28. A point is adjacent to a clique vertex
exactly when the point is not on the vertex's line; points are pairwise
nonadjacent and there are no edges between the two cliques. -/
def fanoAdj (u v : Fin 63) : Prop :=
  u ≠ v ∧
    ((u.val < 7 ∧ 7 ≤ v.val ∧ u.val ∉ fanoLines.getD (lineOf v.val) []) ∨
      (v.val < 7 ∧ 7 ≤ u.val ∧ v.val ∉ fanoLines.getD (lineOf u.val) []) ∨
      (7 ≤ u.val ∧ 7 ≤ v.val ∧ sideOf u.val = sideOf v.val))

/-- The 63-vertex Fano complement-incidence graph. -/
def fanoGraph : SimpleGraph (Fin 63) where
  Adj := fanoAdj
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, h.2.elim (fun h' => Or.inr (Or.inl h')) fun h' =>
      h'.elim (fun h'' => Or.inl h'') fun h'' => Or.inr (Or.inr ⟨h''.2.1, h''.1, h''.2.2.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩


/-! ### Semantics of the custom invariant `i(G)` -/

/-- `i(G)` is attained: some independent dominating set has exactly `i(G)` vertices. -/
theorem exists_isIndependentDominating_card_eq :
    ∃ D : Finset V, IsIndependentDominating G (D : Set V) ∧ D.card = indepDominationNumber G := by
  sorry

omit [Fintype V] in
/-- `i(G)` is a lower bound for the size of every independent dominating set. -/
theorem indepDominationNumber_le_card {D : Finset V} (hD : IsIndependentDominating G (D : Set V)) : indepDominationNumber G ≤ D.card := by
  sorry

/-! ### Measurements of the explicit counterexample -/

theorem fanoGraph_connected : fanoGraph.Connected := by
  sorry

theorem fanoGraph_card_vertices : Fintype.card (Fin 63) = 63 := by
  sorry

theorem fanoGraph_edgeSet_ncard : fanoGraph.edgeSet.ncard = 980 := by
  sorry

theorem maxDeg_fanoGraph : maxDeg fanoGraph = 32 := by
  sorry

/-- `M` is exactly the set of the seven Fano point vertices `0, …, 6`. -/
theorem maxDegreeVertices_fanoGraph : maxDegreeVertices fanoGraph = {v | v.val < 7} := by
  sorry

theorem maxDegreeVertices_ncard : (maxDegreeVertices fanoGraph).ncard = 7 := by
  sorry

theorem maxDegreeVertices_isIndepSet : fanoGraph.IsIndepSet (maxDegreeVertices fanoGraph) := by
  sorry

/-- `m(G[M]) = 0`. -/
theorem induce_maxDegreeVertices_edgeSet_ncard :
    (fanoGraph.induce (maxDegreeVertices fanoGraph)).edgeSet.ncard = 0 := by
  sorry

/-- `α(G[V - M]) = 2`. -/
theorem indepNum_outside_maxDegreeVertices :
    (fanoGraph.induce (maxDegreeVertices fanoGraph)ᶜ).indepNum = 2 := by
  sorry

/-- `{1, 7, 39}` is an independent dominating set. -/
theorem isIndependentDominating_witness :
    IsIndependentDominating fanoGraph (({1, 7, 39} : Finset (Fin 63)) : Set (Fin 63)) := by
  sorry

/-- `i(G) = 3`. -/
theorem indepDominationNumber_fanoGraph : indepDominationNumber fanoGraph = 3 := by
  sorry

/-! ### Refutations -/

/-- Written on the Wall II, Conjecture 422a, is false. -/
theorem not_conjecture422a :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → 3 < Fintype.card V →
      indepDominationNumber G ≤
        (G.induce (maxDegreeVertices G)ᶜ).indepNum +
          2 * ((G.induce (maxDegreeVertices G)).edgeSet.ncard / 3) := by
  sorry

/-- DeLaViña–Pepper–Waller (2011), Conjecture 2.3, is false. -/
theorem not_conjecture2_3 :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (indepDominationNumber G : ℚ) ≤
        (G.induce (maxDegreeVertices G)ᶜ).indepNum +
          2 / 3 * ((G.induce (maxDegreeVertices G)).edgeSet.ncard : ℚ) := by
  sorry

/-- DeLaViña–Pepper–Waller (2011), Conjecture 2.4, is false. -/
theorem not_conjecture2_4 :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsIndepSet (maxDegreeVertices G) →
      indepDominationNumber G ≤ (G.induce (maxDegreeVertices G)ᶜ).indepNum := by
  sorry

end Wow422a
