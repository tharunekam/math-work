import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

namespace E138Regularity.Higher.FreimanRank

/-- On the original finite progression even a very large residue step
does not increase the number of possible integer index sums. -/
theorem original_multiset_index_sum_le {L : ℕ} (s : Multiset (Fin L)) :
    (s.map Fin.val).sum ≤ s.card * (L - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    have hi := i.isLt
    omega

theorem original_progression_multiset_sum {A : Type*} [AddCommMonoid A]
    {L : ℕ} (a q : A) (s : Multiset (Fin L)) :
    (s.map (fun i => a + i.val • q)).sum = s.card • a + (s.map Fin.val).sum • q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, succ_nsmul, add_nsmul]
    ac_rfl

/-- The horizontal h-sum of actual sites lies in the image of a single
interval of length h(L−1)+1, independently of the ambient group. -/
theorem original_sum_has_bounded_physical_index {A : Type*} [AddCommMonoid A]
    {L h : ℕ} (a q : A) (s : Multiset (Fin L)) (hs : s.card = h) :
    ∃ t : Fin (h * (L - 1) + 1), (s.map (fun i => a + i.val • q)).sum = h • a + t.val • q := by
  have ht := original_multiset_index_sum_le s
  rw [hs] at ht
  exact ⟨⟨_,Nat.lt_succ_of_le ht⟩,by rw [original_progression_multiset_sum, hs]⟩

/-- The sharp numerical conclusion for every nonaffine row after applying
the planar graph lower bound and the original progression upper bound. -/
theorem sharp_original_progression_row_budget {h N L M : ℚ}
    (positive : 0 < h) (planar : h * (h + 1) / 2 * N - h ^ 2 + 1 ≤ M)
    (interval : M ≤ h * (L - 1) + 1) : (h + 1) * N ≤ 2 * L + 2 * h - 2 := by
  by_contra wrong
  have extra := mul_pos positive (sub_pos.mpr (lt_of_not_ge wrong))
  nlinarith only [planar, interval, extra]

/-- The original numeric sum across the two blocks uniquely determines
the number of upper-block sites. This is the genuine Freiman relation
in the family attaining equality at every order. -/
theorem original_two_block_tag_unique {D i j u v : ℕ} (hu : u < D) (hv : v < D)
    (eq : i * D + u = j * D + v) : i = j := by
  have before (a b z : ℕ) (ab : a < b) (hz : z < D) : a * D + z < b * D := calc
    _ < a * D + D := Nat.add_lt_add_left hz _
    _ = (a + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ b * D := Nat.mul_le_mul_right D ab
  by_contra neq
  rcases lt_or_gt_of_ne neq with low | high
  · have h := before i j u low hu
    omega
  · have h := before j i v high hv
    omega

end E138Regularity.Higher.FreimanRank
