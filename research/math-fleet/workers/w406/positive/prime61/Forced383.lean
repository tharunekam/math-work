import MathFleet.W114.WitnessDerives

/-! A necessary zero boundary of the registered 127 arm of the prime-61 row.
This uses only the local price and successor rules from TheBarLab's reduction.
It is independent of the particular W114/W406 certificates. -/
open Finset

namespace MathFleet.W406.ForcedBoundary
open MathFleet.W114

set_option maxRecDepth 32768

private theorem exponentBound (k n : ℕ) (h : 2 ^ k ≤ n + 1) :
    k < (n + 1).log2 + 1 :=
  Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero n)).2 h)

private theorem positiveDenominator {H : ℕ} (h : 2 ≤ H) : 0 < (H : ℚ) - 1 := by
  have lower : (1 : ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  linarith

private theorem partialBudget {b D z H e f : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b 1 D X z H e cost rate) (hf : f ∈ X) :
    rate + cost f < 1 - ((D : ℚ) / (3 ^ (1 + 1) * (∏ g ∈ X, g) : ℕ)) / 2 := by
  obtain ⟨he, hH, _, _, hcost, _, _, _, budget⟩ := row
  have baseNonnegative : 0 ≤ 2 / ((H : ℚ) - 1) :=
    div_nonneg (by norm_num) (positiveDenominator hH).le
  have costLeSum : cost f ≤ ∑ g ∈ X, cost g :=
    single_le_sum (fun g hg => baseNonnegative.trans (hcost g hg)) hf
  have twoLe : 2 ≤ (2 : ℚ) ^ e := by
    calc
      2 = (2 : ℚ) ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have powNonnegative : 0 ≤ (2 : ℚ) ^ e - 2 := sub_nonneg.mpr twoLe
  have firstNonnegative : (0 : ℚ) ≤ 1 / (max 2097153 (min H (6*z-1)) : ℕ) := by positivity
  have secondNonnegative : (0 : ℚ) ≤ 8 / (3 * ((2 : ℚ) ^ e - 2)) := by positivity
  have smallNonnegative : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ 100 := by positivity
  simp only [Nat.cast_one, one_mul] at budget
  linarith only [budget, firstNonnegative, secondNonnegative, smallNonnegative, costLeSum]

private abbrev factors127 : Finset ℕ := {13, 19, 43, 47, 61, 127}
private abbrev factors151 : Finset ℕ := {13, 43, 47, 61, 127, 151}
private abbrev factors383 : Finset ℕ := {13, 43, 47, 61, 127, 151, 383}

theorem forced151 {l : ℕ} (h : Derives (l+1) 127 1 68719476736 factors127) :
    Derives l 151 1 549755813888 factors151 := by
  rcases h with ht | ⟨z, H, e, cost, rate, row, edges⟩
  · exact False.elim ((by decide : ¬ 2 * (3^(1+1) * (∏ f ∈ factors127, f)) ≤ 68719476736) ht)
  have tight : rate + cost 19 < (1 : ℚ) / 75 :=
    lt_trans (partialBudget row (by decide : 19 ∈ factors127)) (by decide +kernel)
  obtain ⟨_, hH, _, hr, hc, _, _, prices, _⟩ := row
  have floorNonnegative : 0 ≤ 2 / ((H : ℚ) - 1) :=
    div_nonneg (by norm_num) (positiveDenominator hH).le
  have hc19 := hc 19 (by decide)
  have H151 : 151 ≤ H := by
    by_contra! small
    have cap : (H : ℚ) ≤ 150 := by exact_mod_cast (show H ≤ 150 by omega)
    have bound : (1 : ℚ)/75 ≤ 2/((H:ℚ)-1) :=
      (le_div_iff₀ (positiveDenominator hH)).2 (by linarith)
    linarith only [tight, bound, hr, hc19, floorNonnegative]
  have z151 : 151 < z := by
    by_contra! closed
    let k : Fin ((H + 1).log2 + 1) := ⟨3, exponentBound 3 H (by omega)⟩
    have paid := prices k ⟨0, by decide⟩ {19} (by decide) (by exact (show 1 ≤ (3 : ℕ) by decide +kernel))
      closed H151 (by exact (show Nat.Prime 151 by decide +kernel)) (Or.inr ⟨19, by decide⟩)
    have charge : (1 : ℚ) / 75 ≤ cost 19 := by
      norm_num [candidate, k] at paid ⊢
      exact paid
    linarith only [tight, charge, hr, floorNonnegative]
  let k : Fin ((z + 1).log2 + 1) := ⟨3, exponentBound 3 z (by omega)⟩
  have next := edges k ⟨0, by decide⟩ {19} (by decide) (by exact (show 1 ≤ (3 : ℕ) by decide +kernel))
      (by exact (show (127 : ℕ) < 151 by decide +kernel)) z151 (by exact (show Nat.Prime 151 by decide +kernel)) (by exact (show 151 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
  have same : insert 151 (factors127 \ {19}) = factors151 := by decide
  rw [← same]
  exact next

theorem forced383 {l : ℕ} (h : Derives (l+1) 151 1 549755813888 factors151) :
    Derives l 383 0 70368744177664 factors383 := by
  rcases h with ht | ⟨z, H, e, cost, rate, row, edges⟩
  · exact False.elim ((by decide : ¬ 2 * (3^(1+1) * (∏ f ∈ factors151, f)) ≤ 549755813888) ht)
  have tight : rate + cost 61 < (1 : ℚ) / 160 :=
    lt_trans (partialBudget row (by decide : 61 ∈ factors151)) (by decide +kernel)
  obtain ⟨_, hH, _, hr, hc, _, _, prices, _⟩ := row
  have hc61 := hc 61 (by decide)
  have H487 : 487 ≤ H := by
    by_contra! small
    have cap : (H : ℚ) ≤ 486 := by exact_mod_cast (show H ≤ 486 by omega)
    have bound : (1 : ℚ)/320 ≤ 2/((H:ℚ)-1) :=
      (le_div_iff₀ (positiveDenominator hH)).2 (by linarith)
    linarith only [tight, bound, hr, hc61]
  have z383 : 383 < z := by
    by_contra! closed
    let k3 : Fin ((H + 1).log2 + 1) := ⟨3, exponentBound 3 H (by omega)⟩
    let k7 : Fin ((H + 1).log2 + 1) := ⟨7, exponentBound 7 H (by omega)⟩
    have paid383 := prices k7 ⟨1, by decide⟩ ∅ (by decide) (by exact (show 1 ≤ (7 : ℕ) by decide +kernel))
      closed (show 383 ≤ H by omega) (by exact (show Nat.Prime 383 by decide +kernel)) (Or.inl (by exact (show (1 : ℕ) ≠ 0 by decide)))
    have paid487 := prices k3 ⟨0, by decide⟩ {61} (by decide) (by exact (show 1 ≤ (3 : ℕ) by decide +kernel))
      (show z ≤ 487 by omega) H487 (by exact (show Nat.Prime 487 by decide +kernel)) (Or.inr ⟨61, by decide⟩)
    have chargeRate : (1 : ℚ) / 191 ≤ rate := by
      norm_num [candidate, k7] at paid383 ⊢
      exact paid383
    have charge61 : (1 : ℚ) / 243 ≤ cost 61 := by
      norm_num [candidate, k3] at paid487 ⊢
      exact paid487
    linarith only [tight, chargeRate, charge61]
  let k : Fin ((z + 1).log2 + 1) := ⟨7, exponentBound 7 z (by omega)⟩
  have next := edges k ⟨1, by decide⟩ ∅ (by decide) (by exact (show 1 ≤ (7 : ℕ) by decide +kernel))
      (by exact (show (151 : ℕ) < 383 by decide +kernel)) z383 (by exact (show Nat.Prime 383 by decide +kernel)) (by exact (show 383 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
  have same : insert 383 (factors151 \ ∅) = factors383 := by decide
  rw [← same]
  exact next

/-- Every witness of the registered prime-61 arm rooted at 127 contains this
zero state after two local steps, regardless of the certificates' cutoffs. -/
theorem witness127_forces383 (h : HasWitness 43 127 1 68719476736 factors127) :
    HasWitness 41 383 0 70368744177664 factors383 :=
  derives_hasWitness (forced383 (forced151 (hasWitness_derives h)))

end MathFleet.W406.ForcedBoundary
