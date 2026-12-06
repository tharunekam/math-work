import Mathlib

/-! Extending one of two finite coordinate sets. These identities are
pointwise in the old sets, with no invariance requirement on the score of
the resulting union. Averaging independent uniform old sets gives the
adjacent-radius alignment of rooted edge and square objectives. -/

namespace MathFleet.W58.RootedDimensionAlignment

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of scores after adding a new axis outside the prescribed set. -/
def extensionSum (A U : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ i ∈ univ \ A, f (insert i U)

/-- Average over axes absent from A. The averaging statements below suppose
there is at least one such axis. -/
noncomputable def extensionMean (A U : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  extensionSum A U f / ((Fintype.card ι : ℝ) - A.card)

theorem completed_sum (A U : Finset ι) (f : Finset ι → ℝ) (h : A ⊆ U) :
    extensionSum A U f + (A.card : ℝ) * f U = ∑ i, f (insert i U) := by
  have inside : ∑ i ∈ A, f (insert i U) = (A.card : ℝ) * f U := by
    calc
      ∑ i ∈ A, f (insert i U) = ∑ _ ∈ A, f U := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.insert_eq_of_mem (h hi)]
      _ = _ := by simp
  rw [← inside]
  exact Finset.sum_sdiff (f := fun i => f (insert i U)) (Finset.subset_univ A)

/-- The score can distinguish the actual labelled union. Adding a mark
outside K is a positive mixture of holding the old union fixed and
enlarging the set of radius coordinates R by one. -/
theorem align_extension (R K : Finset ι) (f : Finset ι → ℝ)
    (hRN : R.card < Fintype.card ι) :
    extensionMean K (R ∪ K) f =
      ((R.card : ℝ) - K.card) / ((Fintype.card ι : ℝ) - K.card) * f (R ∪ K) +
      ((Fintype.card ι : ℝ) - R.card) / ((Fintype.card ι : ℝ) - K.card) *
        extensionMean R (R ∪ K) f := by
  have hr : (0 : ℝ) < (Fintype.card ι : ℝ) - R.card := by
    exact sub_pos.mpr (by exact_mod_cast hRN)
  have hs :=
    (completed_sum K (R ∪ K) f Finset.subset_union_right).trans
      (completed_sum R (R ∪ K) f Finset.subset_union_left).symm
  have hR : ((Fintype.card ι : ℝ) - R.card) * extensionMean R (R ∪ K) f =
      extensionSum R (R ∪ K) f := by
    unfold extensionMean
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ (ne_of_gt hr))
  have hsum : extensionSum K (R ∪ K) f =
      ((R.card : ℝ) - K.card) * f (R ∪ K) + extensionSum R (R ∪ K) f := by
    linarith only [hs]
  calc
    extensionMean K (R ∪ K) f =
        (((R.card : ℝ) - K.card) * f (R ∪ K) + extensionSum R (R ∪ K) f) /
          ((Fintype.card ι : ℝ) - K.card) := by
      rw [extensionMean, hsum]
    _ = _ := by
      rw [← hR]
      simp only [div_eq_mul_inv]
      ring

/-- The coefficients in the alignment form a probability vector. -/
theorem alignment_weights {N r k : ℕ} (hkr : k ≤ r) (hrN : r < N) :
    0 ≤ ((r : ℝ) - k) / ((N : ℝ) - k) ∧
    0 ≤ ((N : ℝ) - r) / ((N : ℝ) - k) ∧
    ((r : ℝ) - k) / ((N : ℝ) - k) + ((N : ℝ) - r) / ((N : ℝ) - k) = 1 := by
  have hr : (r : ℝ) < N := by exact_mod_cast hrN
  have hk : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have den : 0 < (N : ℝ) - k := sub_pos.mpr (hk.trans_lt hr)
  refine ⟨div_nonneg (sub_nonneg.mpr hk) den.le, div_nonneg (sub_nonneg.mpr hr.le) den.le, ?_⟩
  rw [← add_div, div_eq_one_iff_eq (ne_of_gt den)]
  ring

theorem mean_payoff (A U : Finset ι) (f g : Finset ι → ℝ) (price : ℝ) :
    extensionMean A U f - price * extensionMean A U g =
      extensionMean A U (fun V => f V - price * g V) := by
  unfold extensionMean extensionSum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem mean_le (A U : Finset ι) (f : Finset ι → ℝ) (C : ℝ)
    (hA : A.card < Fintype.card ι) (h : ∀ i ∈ univ \ A, f (insert i U) ≤ C) :
    extensionMean A U f ≤ C := by
  have hd : 0 < (Fintype.card ι : ℝ) - A.card := by
    exact sub_pos.mpr (by exact_mod_cast hA)
  have hc : (((univ \ A : Finset ι).card : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ A)]
  apply (div_le_iff₀ hd).mpr
  calc
    extensionSum A U f ≤ ∑ _ ∈ (univ \ A : Finset ι), C := Finset.sum_le_sum h
    _ = ((Fintype.card ι : ℝ) - A.card) * C := by
      rw [Finset.sum_const, nsmul_eq_mul, hc]
    _ = _ := mul_comm _ _

/-- Two different orders of observation can be priced on exactly the same
enlarged faces. The upper bound is valid for every real price. -/
theorem staggered_price_le (R K : Finset ι) (f g : Finset ι → ℝ) (price C : ℝ)
    (hKR : K.card ≤ R.card) (hRN : R.card < Fintype.card ι)
    (h : ∀ i ∈ univ \ K, f (insert i (R ∪ K)) - price * g (insert i (R ∪ K)) ≤ C) :
    ((R.card : ℝ) - K.card) / ((Fintype.card ι : ℝ) - K.card) * f (R ∪ K) +
      ((Fintype.card ι : ℝ) - R.card) / ((Fintype.card ι : ℝ) - K.card) *
        extensionMean R (R ∪ K) f - price * extensionMean K (R ∪ K) g ≤ C := by
  rw [← align_extension R K f hRN, mean_payoff]
  exact mean_le K (R ∪ K) _ C (hKR.trans_lt hRN) h

#print axioms completed_sum
#print axioms align_extension
#print axioms staggered_price_le

end MathFleet.W58.RootedDimensionAlignment
