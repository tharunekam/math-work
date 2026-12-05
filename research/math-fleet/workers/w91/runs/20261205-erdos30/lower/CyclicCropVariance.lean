import SingerBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The unnormalized second moment of actual translated Sidon-window counts. -/

open scoped BigOperators

namespace W38.CyclicCropVariance

variable {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Each represented ordered pair of distinct offsets contributes exactly one
to the second moment. The remaining contributions are diagonal. -/
theorem sidon_translate_second_moment (S : Finset G) (hs : IsSidon (S : Set G))
    (T : Finset I) (v : I → G) (hv : Set.InjOn v (T : Set I)) :
    (∑ t : G, ((T.filter (fun i => t + v i ∈ S)).card) ^ 2) =
      S.card * T.card +
      (T.offDiag.filter (fun p => ∃ t : G, t + v p.1 ∈ S ∧ t + v p.2 ∈ S)).card := by
  classical
  let x : G → I → ℕ := fun t i => if t + v i ∈ S then 1 else 0
  let c : I × I → ℕ := fun p => ∑ t : G, x t p.1 * x t p.2
  have hdiag (i : I) : c (i,i) = S.card := by
    calc
      _ = ∑ t : G, if t + v i ∈ S then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : t + v i ∈ S <;> simp [x, h]
      _ = ∑ z : G, if z ∈ S then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addRight (v i)) _ _ (fun _ => rfl)
      _ = S.card :=
        (Finset.card_eq_sum_ite (s := S) (t := Finset.univ) (Finset.subset_univ _)).symm
  have hoff (p : I × I) (hp : p ∈ T.offDiag) :
      c p = if ∃ t : G, t + v p.1 ∈ S ∧ t + v p.2 ∈ S then 1 else 0 := by
    let B := Finset.univ.filter (fun t : G => t + v p.1 ∈ S ∧ t + v p.2 ∈ S)
    obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hp
    have hsep : v p.1 ≠ v p.2 := fun h => hne (hv hi hj h)
    have hc : c p = B.card := by
      calc
        _ = ∑ t : G, if t + v p.1 ∈ S ∧ t + v p.2 ∈ S then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases h₁ : t + v p.1 ∈ S <;> by_cases h₂ : t + v p.2 ∈ S <;>
            simp [x, h₁, h₂]
        _ = B.card := (Finset.card_filter _ Finset.univ).symm
    have hle : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      obtain ⟨hti, htj⟩ := (Finset.mem_filter.mp (show t ∈ B from ht)).2
      obtain ⟨hui, huj⟩ := (Finset.mem_filter.mp (show u ∈ B from hu)).2
      have he : (t + v p.1) + (u + v p.2) = (u + v p.1) + (t + v p.2) := by ac_rfl
      rcases hs _ hti _ hui _ huj _ htj he with h | h
      · exact add_right_cancel h.1
      · exact (hsep (add_left_cancel h.1)).elim
    rw [hc]
    by_cases h : ∃ t : G, t + v p.1 ∈ S ∧ t + v p.2 ∈ S
    · rw [if_pos h]
      obtain ⟨t, ht⟩ := h
      have hpos := Finset.card_pos.mpr
        (show B.Nonempty from ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
      omega
    · rw [if_neg h]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h ⟨t, (Finset.mem_filter.mp (show t ∈ B from ht)).2⟩
  have hexpand (t : G) : ((T.filter (fun i => t + v i ∈ S)).card) ^ 2 =
      ∑ p ∈ T ×ˢ T, x t p.1 * x t p.2 := by
    have hc : (T.filter (fun i => t + v i ∈ S)).card = ∑ i ∈ T, x t i :=
      Finset.card_filter _ _
    rw [hc, pow_two, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  calc
    _ = ∑ t : G, ∑ p ∈ T ×ˢ T, x t p.1 * x t p.2 :=
      Finset.sum_congr rfl (fun t _ => hexpand t)
    _ = ∑ p ∈ T ×ˢ T, c p := Finset.sum_comm
    _ = (∑ p ∈ T.diag, c p) + ∑ p ∈ T.offDiag, c p := by
      rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    _ = _ := by
      congr 1
      · rw [Finset.sum_diag]
        simp [hdiag, Nat.mul_comm]
      · calc
          _ = ∑ p ∈ T.offDiag, if ∃ t : G, t + v p.1 ∈ S ∧ t + v p.2 ∈ S then 1 else 0 :=
            Finset.sum_congr rfl hoff
          _ = _ := (Finset.card_filter _ _).symm

/-- The cyclic interval of length a has at most a(a-1) represented pairs. -/
theorem cyclic_window_second_moment {M : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (a : ℕ) (ha : a ≤ M) :
    (∑ t : ZMod M, (((Finset.range a).filter (fun (i : ℕ) => t + (i : ZMod M) ∈ S)).card) ^ 2) ≤
      S.card * a + a * (a - 1) := by
  classical
  have hi : Set.InjOn (fun i : ℕ => (i : ZMod M)) (Finset.range a : Set ℕ) := by
    intro i h₁ j h₂ he
    have hiM := (Finset.mem_range.mp h₁).trans_le ha
    have hjM := (Finset.mem_range.mp h₂).trans_le ha
    simpa only [ZMod.val_natCast_of_lt hiM, ZMod.val_natCast_of_lt hjM] using congrArg ZMod.val he
  rw [sidon_translate_second_moment S hs (Finset.range a) (fun i : ℕ => (i : ZMod M)) hi]
  simp only [Finset.card_range]
  apply Nat.add_le_add_left
  calc
    _ ≤ (Finset.range a).offDiag.card := Finset.card_filter_le _ _
    _ = _ := by rw [Finset.offDiag_card, Finset.card_range, Nat.mul_sub_one]

end W38.CyclicCropVariance
