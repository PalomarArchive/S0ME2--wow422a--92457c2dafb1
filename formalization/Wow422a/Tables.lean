module

public import Wow422a.Defs

/-!
# The Fano counterexample: proofs

Finite facts about the explicit graph are checked by kernel reduction
(`decide +kernel`, which adds no axioms); everything else is structural.
-/

@[expose] public section

open SimpleGraph Finset

namespace Wow422a

instance (u v : Fin 63) : Decidable (fanoAdj u v) := by
  unfold fanoAdj; infer_instance

instance : DecidableRel fanoGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (fanoAdj u v))

/-! ### Kernel-checked finite tables -/

theorem fano_degree_table :
    ∀ v : Fin 63, (univ.filter (fanoAdj v)).card = if v.val < 7 then 32 else 31 := by
  decide +kernel

/-- Each line contains three points, and every point lies on exactly three lines. -/
theorem fano_lines_incidence :
    (∀ l < 7, (fanoLines.getD l []).length = 3) ∧
      ∀ p < 7, ((List.range 7).filter fun l => p ∈ fanoLines.getD l []).length = 3 := by
  decide +kernel

/-- Any two Fano lines (equal or not) meet. -/
theorem fano_lines_meet :
    ∀ l < 7, ∀ m < 7, ∃ p < 7, p ∈ fanoLines.getD l [] ∧ p ∈ fanoLines.getD m [] := by
  decide +kernel

/-- A common point of two Fano lines (the first point of `l` that lies on `m`). -/
def meet (l m : ℕ) : ℕ :=
  ((fanoLines.getD l []).find? (· ∈ fanoLines.getD m [])).getD 0

/-- For every set `{a, b}` of at most two vertices, a vertex outside it that is
adjacent to neither `a` nor `b`. The branches are the three cases of the
informal proof:
* (A) two points: a third point;
* (C) a point `p` and a clique vertex: a vertex of line `Lₚ ∋ p` in the other clique;
* (B) two clique vertices: on one side, any vertex of the other clique; on
  opposite sides, a common point of their lines. -/
def undominated (a b : Fin 63) : Fin 63 :=
  Fin.ofNat 63 <|
    if a.val < 7 then
      if b.val < 7 then ([0, 1, 2].find? fun p => p ≠ a.val ∧ p ≠ b.val).getD 0
      else 7 + 28 * (1 - sideOf b.val) + 4 * a.val
    else if b.val < 7 then 7 + 28 * (1 - sideOf a.val) + 4 * b.val
    else if sideOf a.val = sideOf b.val then 7 + 28 * (1 - sideOf a.val)
    else meet (lineOf a.val) (lineOf b.val)

theorem undominated_spec :
    ∀ a b : Fin 63, undominated a b ≠ a ∧ undominated a b ≠ b ∧
      ¬ fanoAdj (undominated a b) a ∧ ¬ fanoAdj (undominated a b) b := by
  decide +kernel

theorem witness_independent_dominating :
    (∀ u ∈ ({1, 7, 39} : Finset (Fin 63)), ∀ v ∈ ({1, 7, 39} : Finset (Fin 63)), ¬ fanoAdj u v) ∧
      ∀ v : Fin 63, v ∉ ({1, 7, 39} : Finset (Fin 63)) →
        ∃ w ∈ ({1, 7, 39} : Finset (Fin 63)), fanoAdj v w := by
  decide +kernel

/-- Distinct clique vertices on the same side are adjacent. -/
theorem same_side_adj :
    ∀ u v : Fin 63, 7 ≤ u.val → 7 ≤ v.val → u ≠ v → sideOf u.val = sideOf v.val → fanoAdj u v := by
  decide +kernel

theorem side_lt_two : ∀ v : Fin 63, sideOf v.val < 2 := by
  decide +kernel

/-- Every vertex is within distance two of vertex `7`. -/
theorem near_seven :
    ∀ v : Fin 63, v = 7 ∨ fanoAdj 7 v ∨ ∃ w, fanoAdj 7 w ∧ fanoAdj w v := by
  decide +kernel

theorem degree_sum_table : ∑ v : Fin 63, (if v.val < 7 then 32 else 31) = 1960 := by
  decide +kernel

end Wow422a
