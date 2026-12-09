import TotientCutoff
import PrimeTailMarkov

/-! Periodic approximation of the A382837 membership function in positive-integer mean. -/

namespace A382837Density

open Finset Filter A071324 A071324.Density A071324.PrimeShell
open scoped Topology

noncomputable def deficitCutoff (Z n : ℕ) : ℝ := 1 - cutoff Z n - totientCutoff Z n

theorem deficitCutoff_congr {Z n m : ℕ} (h : AgreesThrough Z n m) :
    deficitCutoff Z n = deficitCutoff Z m := by
  rw [deficitCutoff, deficitCutoff, cutoff_congr h, totientCutoff_congr h]

theorem deficitCutoff_periodic (Z : ℕ) : Function.Periodic (deficitCutoff Z) Z.factorial := by
  intro n
  apply deficitCutoff_congr
  intro d hd hZ
  exact (Nat.dvd_add_iff_left (Nat.dvd_factorial hd hZ)).symm

theorem deficitCutoff_error {Z n : ℕ} (hZ : 0 < Z) (hn : 0 < n) :
    |deficit n - deficitCutoff Z n| ≤ 1/(Z : ℝ) + primeTail Z n := by
  have hP := totientCutoff_sub_ratio_bounds hn Z
  have hA := cutoff_error hZ hn
  have he : deficit n - deficitCutoff Z n =
      -(normalizedValue n - cutoff Z n) + (totientCutoff Z n - totientRatio n) := by
    unfold deficit deficitCutoff
    ring
  rw [he]
  calc
    _ ≤ |-(normalizedValue n - cutoff Z n)| + |totientCutoff Z n - totientRatio n| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_of_nonneg hP.1]; exact add_le_add hA hP.2

/-- Agreement of all small divisors, together with the explicit prime support of the
model integer, leaves only the global large-prime tail at n. -/
theorem deficit_model_error {Z n s : ℕ} (hZ : 0 < Z) (hn : 0 < n) (hs : 0 < s)
    (h : AgreesThrough Z n s) (hsup : ∀ p ∈ s.primeFactors, p ≤ Z) :
    |deficit n - deficit s| ≤ 2/(Z : ℝ) + primeTail Z n := by
  have hA := normalized_close_of_dvd_agree hZ hn hs h
  have hP := totientCutoff_sub_ratio_bounds hn Z
  have he : totientCutoff Z n = totientRatio s :=
    (totientCutoff_congr h).trans (totientCutoff_eq_ratio_of_supported hs hsup)
  rw [he] at hP
  have hdiff : deficit n - deficit s =
      -(normalizedValue n - normalizedValue s) + (totientRatio s - totientRatio n) := by
    unfold deficit
    ring
  rw [hdiff]
  calc
    _ ≤ |-(normalizedValue n - normalizedValue s)| + |totientRatio s - totientRatio n| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_of_nonneg hP.1]; exact add_le_add hA hP.2

/-- An exact pointwise-in-N frequency bound for discrepancy at any positive threshold. -/
theorem deficitCutoff_bad_freq_le {Z N : ℕ} (hZ : 0 < Z) (hN : 0 < N) {u : ℝ} (hu : 0 < u) :
    freq (fun n => u ≤ |deficit n - deficitCutoff Z n|) N ≤ (2/(Z : ℝ))/u := by
  let E := fun n => u ≤ |deficit n - deficitCutoff Z n|
  let F := fun _ : ℕ => True
  have hmark := weightedMarkov (F := F) (E := E) (b := u) (K := 1/(Z : ℝ))
    (by positivity) (primeTail_nonneg Z)
    (fun n hn _ hE => le_trans hE (deficitCutoff_error hZ hn)) N
  have he : (fun n => F n ∧ E n) = E := by funext n; simp [F]
  have hfreq : freq F N = 1 := freq_eq_one_of_all (fun _ _ => True.intro) hN
  rw [he, hfreq, mul_one] at hmark
  have htail := weightedMean_primeTail_le F Z N hZ hN
  apply (le_div_iff₀ hu).mpr
  change freq E N * u ≤ _
  calc
    freq E N * u = u * freq E N := mul_comm _ _
    _ ≤ 1/(Z : ℝ) + weightedMean F (primeTail Z) N := hmark
    _ ≤ 1/(Z : ℝ) + 1/(Z : ℝ) := add_le_add le_rfl htail
    _ = 2/(Z : ℝ) := by ring

end A382837Density
