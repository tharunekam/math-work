import Mathlib

/-! Finite marked-row tail and moment bounds under a subset density cap. -/

namespace MathFleet.W58.MarkedRestrictionBudget

open scoped Classical

/-- If every k selected rows obey the cap on their mean, fewer than k rows exceed it. -/
theorem high_card_lt {ι : Type*} [Fintype ι] (q : ι → ℝ) (C : ℝ) (k : ℕ)
    (hk : 0 < k)
    (hcap : ∀ T : Finset ι, T.card = k → (∑ i ∈ T, q i) ≤ (k : ℝ) * C) :
    ((Finset.univ : Finset ι).filter (fun i => C < q i)).card < k := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : (∑ _i ∈ T, C) < ∑ i ∈ T, q i :=
    Finset.sum_lt_sum_of_nonempty hne (fun i hi => (Finset.mem_filter.mp (hT hi)).2)
  have hbad : (k : ℝ) * C < ∑ i ∈ T, q i := by
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using hlt
  exact (not_lt_of_ge (hcap T hcard)) hbad

/-- The indicator of a marked mean above the chosen cap. -/
noncomputable def excessFlag (q C : ℝ) : ℝ := if C < q then 1 else 0

theorem one_test (q z C : ℝ) (hq : q ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    q * z ≤ C * z + (1 - C) * excessFlag q C := by
  unfold excessFlag
  by_cases h : C < q
  · rw [if_pos h]
    nlinarith only [hq, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hz.2)]
  · rw [if_neg h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hz.1]

/-- Weighted bound for every bounded test of a marked mean. -/
theorem weighted_test {ι : Type*} [Fintype ι] (w q z : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, q i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    (∑ i, w i * q i * z i) ≤ C * (∑ i, w i * z i) +
        (1 - C) * (∑ i, w i * excessFlag (q i) C) := by
  calc
    _ ≤ ∑ i, w i * (C * z i + (1 - C) * excessFlag (q i) C) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_test (q i) (z i) C (hq i) (hz i)) (hw i)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem second_moment {ι : Type*} [Fintype ι] (w q : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ i, w i * (q i)^2) ≤ C * (∑ i, w i * q i) +
        (1 - C) * (∑ i, w i * excessFlag (q i) C) := by
  simpa only [sq, mul_assoc] using weighted_test w q q C hw (fun i => (hq i).2) hq

/-- Rearranging the finite second-moment budget gives the subface density increment. -/
theorem density_increment (p a D moment : ℝ) (ha : a < p)
    (h : moment ≤ D*p + (1-D)*a) :
    (moment-a)/(p-a) ≤ D := by
  apply (div_le_iff₀ (sub_pos.mpr ha)).mpr
  nlinarith only [h]

#print axioms high_card_lt
#print axioms weighted_test
#print axioms second_moment
#print axioms density_increment

end MathFleet.W58.MarkedRestrictionBudget
