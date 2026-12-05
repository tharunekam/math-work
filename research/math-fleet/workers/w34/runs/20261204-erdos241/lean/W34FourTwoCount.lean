import W34FourTwoComplement
import W34Pruning

/-!
# Aggregate deficit of ordered positive pairs
-/

open scoped BigOperators

namespace W34FourTwoCount

open W34Signed W34FourTwoFamily W34FourTwoMatch W34FourTwoComplement
open W34PackingFamily (Block)

theorem pp_eq_filter {A : Finset ℕ} {t : ℤ} {i j : ℕ} (hij : i ≠ j) :
    pp A t i j = (blocks A t).filter (fun B => (i,j) ∈ B.1.offDiag) := by
  ext B
  simp only [mem_through, Finset.mem_filter, Finset.mem_offDiag,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.empty_subset,
    and_true]
  tauto

theorem sum_pp_card (A : Finset ℕ) (t : ℤ) :
    (∑ p ∈ A.offDiag, (pp A t p.1 p.2).card) = (blocks A t).card * 12 := by
  calc
    _ = ∑ p ∈ A.offDiag, ((blocks A t).filter (fun B => p ∈ B.1.offDiag)).card := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [pp_eq_filter (Finset.mem_offDiag.mp hp).2.2]
    _ = _ := by
      apply W34Pruning.sum_incident_card
      · intro B hB p hp
        obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hp
        have hsub := (mem_blocks.mp hB).1
        exact Finset.mem_offDiag.mpr ⟨hsub hi, hsub hj, hne⟩
      · intro B hB
        have hc := (mem_blocks.mp hB).2.2.1
        rw [Finset.offDiag_card, hc]

theorem sum_pair_bound {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (hk : 1 ≤ A.card) (x : ℕ → ℝ) {R : ℝ} (hr : ∀ u ∈ A, |x u| ≤ R)
    (hx : ∀ B ∈ blocks A t, (∑ u ∈ B.1, x u) = ∑ u ∈ B.2, x u) :
    ((A.card : ℝ) - 2) * (∑ p ∈ A.offDiag, |x p.1 + x p.2|) ≤
      6 * R * ((A.card : ℝ) * ((A.card : ℝ) - 1) * ((A.card : ℝ) - 2) -
        24 * ((blocks A t).card : ℝ)) := by
  have hsum : (∑ p ∈ A.offDiag, ((pp A t p.1 p.2).card : ℝ)) =
      ((blocks A t).card : ℝ) * 12 := by exact_mod_cast sum_pp_card A t
  have hle : A.card ≤ A.card * A.card := by
    calc
      _ = A.card * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  have hoff : (A.offDiag.card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub hle, Nat.cast_mul]
    ring
  calc
    _ = ∑ p ∈ A.offDiag, ((A.card : ℝ) - 2) * |x p.1 + x p.2| := Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ A.offDiag, 6 * R * (((A.card : ℝ) - 2) -
          2 * ((pp A t p.1 p.2).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hp
      exact pair_deficit_bound hB3 t hi hj hne x hr hx
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hsum, hoff]
      ring

end W34FourTwoCount
