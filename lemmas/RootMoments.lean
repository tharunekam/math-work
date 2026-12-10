import RootCounts

/- W878 RootMoments.lean with the Lean 4.33.1 push Not spelling.
   Session sess-20261210-0059-a615. -/

namespace Cage70.Geometry
open Finset Erdos64Cage35

def rootEdges {n : ℕ} (R : Fin n → Fin n → Bool) (x l : Fin n) : ℕ :=
  ∑ z ∈ univ.filter (fun z => distant (fun l u => R u l) l z), pointCount R x z

theorem sum_rootEdges {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (∑ l ∈ univ.filter (fun l => R x l = true), rootEdges R x l) =
      ∑ z, (pointCount R x z)^2 := by
  classical
  calc
    _ = ∑ l, ∑ z, if R x l = true ∧ distant (fun a b => R b a) l z then pointCount R x z else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : R x l = true
      · simp only [hl, ↓reduceIte, true_and, rootEdges, Finset.sum_filter]
      · simp [hl]
    _ = ∑ z, ∑ l, if R x l = true ∧ distant (fun a b => R b a) l z then pointCount R x z else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change lineCount R x z * pointCount R x z = _
      rw [← counts_equal h, pow_two]

theorem sum_pointCount {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (∑ z, pointCount R x z) = 3 * (univ.filter fun u => distant R x u).card := by
  classical
  calc
    _ = ∑ u : Fin n, ∑ z : Fin n, if distant R x u ∧ R u z = true then (1 : ℕ) else 0 := by
      simp only [pointCount, Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ u : Fin n, if distant R x u then (3 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : distant R x u
      · rw [if_pos hu, ← h.rows u, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : R u z = true
        · rw [if_pos ⟨hu,hz⟩, if_pos hz]
        · rw [if_neg (fun hh => hz hh.2), if_neg hz]
      · simp [hu]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
      simp

theorem ordered_collisions {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (∑ l ∈ univ.filter (fun l => R x l = true), rootEdges R x l) =
      3 * (univ.filter fun u => distant R x u).card +
        ∑ z, pointCount R x z * (pointCount R x z - 1) := by
  rw [sum_rootEdges h, ← sum_pointCount h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  cases pointCount R x z with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one]; ring

theorem root_above {n e : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n)
    (many : 3 * e < 3 * (univ.filter fun u => distant R x u).card +
      ∑ z, pointCount R x z * (pointCount R x z - 1)) :
    ∃ l, R x l = true ∧ e < rootEdges R x l := by
  classical
  by_contra hn
  push Not at hn
  have le : (∑ l ∈ univ.filter (fun l => R x l = true), rootEdges R x l) ≤
      ∑ _l ∈ univ.filter (fun l => R x l = true), e := by
    apply Finset.sum_le_sum
    intro l hl
    exact hn l (mem_filter.mp hl).2
  rw [ordered_collisions h, Finset.sum_const, nsmul_eq_mul, h.rows x] at le
  omega

end Cage70.Geometry
#print axioms Cage70.Geometry.root_above
