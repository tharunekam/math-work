import Mathlib

open scoped BigOperators

namespace MathFleet.W28

private theorem finite_factor_loss (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hf
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs := ih hfs
    have hsum : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => (hfs i hi).1)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hfa.2)
    nlinarith [mul_nonneg hfa.1 hsum]

/-- The finite Euler-product loss budget and the missing fifth Fermat prime
    imply a small-base obstruction.  The geometric-series and totient inputs
    are hypotheses, not assertions about every totient solution. -/
theorem two_odd_base_obstruction (m z : ℕ) (F : ℝ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hm : z ≤ m)
    (hF : (3 : ℝ) / 4 * (1 + 1 / 4294967296) ≤ F)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1)
    (hL : (∑ i ∈ s, f i) ≤
      2 * (1 / ((z : ℝ) - 1)) + (1 / ((z : ℝ) - 1)) ^ 2)
    (hR : F * (∏ i ∈ s, (1 - f i)) ≤ (3 : ℝ) / 4 + 1 / (4 * (m : ℝ))) :
    z ≤ 68719476736 := by
  by_contra! hz
  have hzN : 68719476737 ≤ z := by omega
  have hzR : (68719476737 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzN
  have hmR : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : (68719476736 : ℝ) ≤ (z : ℝ) - 1 := by linarith
  have hp : 0 < (z : ℝ) - 1 := by linarith
  have hInv : 1 / ((z : ℝ) - 1) ≤ 1 / (68719476736 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hd
  have hInv0 : 0 ≤ 1 / ((z : ℝ) - 1) := by positivity
  have hSq : (1 / ((z : ℝ) - 1)) ^ 2 ≤ (1 / (68719476736 : ℝ)) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hInv hInv hInv0 (by norm_num)
  have hSmall : (∑ i ∈ s, f i) ≤ 1 / (17179869184 : ℝ) := by
    linarith [hL, hInv, hSq]
  have hF0 : 0 ≤ F := le_trans (by norm_num) hF
  have hFac : 1 - 1 / (17179869184 : ℝ) ≤ ∏ i ∈ s, (1 - f i) := by
    have h := finite_factor_loss s f hf
    linarith
  have hProd : ((3 : ℝ) / 4 * (1 + 1 / 4294967296)) *
      (1 - 1 / 17179869184) ≤ F * (∏ i ∈ s, (1 - f i)) :=
    mul_le_mul hF hFac (by norm_num) hF0
  have hmden : (274877906944 : ℝ) ≤ 4 * (m : ℝ) := by linarith
  have hmInv : 1 / (4 * (m : ℝ)) ≤ 1 / (274877906944 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hmden
  linarith [hProd, hR, hmInv]

end MathFleet.W28
