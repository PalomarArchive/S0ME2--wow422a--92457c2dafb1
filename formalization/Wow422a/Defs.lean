module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Definitions for the WOWII #422a counterexample

This file must stay identical to the definition part of `Challenge.lean`.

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

end Wow422a
