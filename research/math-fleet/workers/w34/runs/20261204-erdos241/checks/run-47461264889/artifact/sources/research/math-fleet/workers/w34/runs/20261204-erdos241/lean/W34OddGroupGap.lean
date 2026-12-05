import W34PerfectRecurrence
import W34CyclotomicModes
import W34SignedTransform

/-!
# Perfect signed triple packing is impossible in odd order

This finite-group theorem concerns the image of a+b-c. It makes no assertion
about an asymptotic coefficient for integer intervals.
-/

open scoped BigOperators

namespace W34OddGroupGap

open W34GroupSigned W34GroupFourier W34CyclotomicModes W34SignedTransform
open W34PerfectRecurrence

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem power_pos_iff (A : Finset G) (χ : AddChar G ℂ) :
    0 < power A χ ↔ amplitude A χ ≠ 0 := by
  rw [power, sq_pos_iff, norm_ne_zero_iff]

theorem signedSupport_ne_univ_of_odd {A : Finset G} (hB3 : IsB3 A)
    (hm : 2 ≤ A.card) (hodd : Nat.Coprime 2 (Fintype.card G)) :
    signedSupport A ≠ Finset.univ := by
  classical
  intro hS
  have hM := perfect_order_identity hB3 hS
  by_cases hm2 : A.card = 2
  · have hfour : (Fintype.card G : ℝ) = 4 := by
      rw [hm2] at hM
      norm_num at hM
      linarith
    have hfour' : Fintype.card G = 4 := by exact_mod_cast hfour
    norm_num [hfour'] at hodd
  have hmr : (2:ℝ) < (A.card:ℝ) := by
    exact_mod_cast (show 2 < A.card by omega)
  have hmp : (0:ℝ) < (A.card:ℝ) := by linarith
  let T := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  have hright : (A.card : ℝ) < (Fintype.card G : ℝ) := by
    nlinarith [mul_pos (sq_pos_of_pos hmp) (show 0 < (A.card : ℝ)-1 by linarith)]
  have hsum : (∑ χ ∈ T, power A χ) =
      (Fintype.card G : ℝ)*(A.card : ℝ)-(A.card : ℝ)^2 := by
    have he := Finset.sum_erase_add (Finset.univ : Finset (AddChar G ℂ))
      (power A) (Finset.mem_univ (0 : AddChar G ℂ))
    change (∑ χ ∈ T, power A χ) + power A 0 = ∑ χ : AddChar G ℂ, power A χ at he
    rw [power_zero, sum_power] at he
    linarith
  have hmix : (∑ χ ∈ T, power A χ * power A (χ+χ)) =
      (Fintype.card G : ℝ)*(A.card : ℝ)^2-(A.card : ℝ)^4 := by
    have he := Finset.sum_erase_add (Finset.univ : Finset (AddChar G ℂ))
      (fun χ => power A χ * power A (χ+χ)) (Finset.mem_univ (0 : AddChar G ℂ))
    change (∑ χ ∈ T, power A χ * power A (χ+χ)) + power A 0 * power A (0+0) =
      ∑ χ : AddChar G ℂ, power A χ * power A (χ+χ) at he
    rw [zero_add, power_zero, sum_power_times_double A (doubled_sum_injOn hB3)] at he
    nlinarith
  have hsome : ∃ χ ∈ T, 0 < power A χ := by
    by_contra! hnone
    have hnp : (∑ χ ∈ T, power A χ) ≤ 0 := Finset.sum_nonpos hnone
    rw [hsum] at hnp
    nlinarith [mul_pos (sub_pos.mpr hright) hmp]
  apply perfect_moments_impossible T (fun χ => χ+χ) (power A) (A.card : ℝ) hmr
  · intro χ hχ
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    simpa only [two_nsmul] using
      nsmul_ne_zero_of_coprime χ 2 hodd (Finset.mem_erase.mp hχ).1
  · intro χ _
    exact sq_nonneg _
  · intro χ _
    exact power_le A χ
  · exact hsome
  · intro χ _ hp
    exact (power_pos_iff A _).mpr
      (double_amplitude_nonzero A χ hodd ((power_pos_iff A χ).mp hp))
  · intro χ hχ hp
    exact perfect_recurrence hB3 hS (Finset.mem_erase.mp hχ).1
      ((power_pos_iff A χ).mp hp)
  · rw [hmix, hsum]
    exact perfect_weighted_mean hM

theorem exists_signed_hole_of_odd {A : Finset G} (hB3 : IsB3 A)
    (hm : 2 ≤ A.card) (hodd : Nat.Coprime 2 (Fintype.card G)) :
    ∃ x : G, x ∉ signedSupport A := by
  classical
  by_contra! h
  exact signedSupport_ne_univ_of_odd hB3 hm hodd
    (Finset.eq_univ_of_forall h)

end W34OddGroupGap
