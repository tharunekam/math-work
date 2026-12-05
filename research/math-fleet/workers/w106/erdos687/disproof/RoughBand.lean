module

public import Mathlib

public section

namespace W106.RoughBand

open Finset Filter

/-- Positive integers up to y avoiding the divisibility rows for all z < p ≤ x. -/
noncomputable def bandSurvivors (z x y : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 y).filter (fun m => ∀ p, p.Prime → z < p → p ≤ x → ¬p ∣ m)

/-- Every nonsmooth band survivor has a prime factor q>x and a short cofactor k.
This works without a restriction y<x²; possible multiple representations are harmless. -/
theorem smooth_or_large_prime_mul {z x y m : ℕ} (hm : m ∈ bandSurvivors z x y) :
    m ∈ Nat.smoothNumbersUpTo y (z + 1) ∨
      ∃ k ∈ Icc 1 (y / (x + 1)), ∃ q ∈ (y / k).primesLE, x < q ∧ q * k = m := by
  classical
  change m ∈ (Icc 1 y).filter _ at hm
  obtain ⟨him, hband⟩ := mem_filter.mp hm
  obtain ⟨hm1, hmy⟩ := mem_Icc.mp him
  by_cases hs : m ∈ Nat.smoothNumbers (z + 1)
  · exact Or.inl (Nat.mem_smoothNumbersUpTo.mpr ⟨hmy, hs⟩)
  right
  rw [Nat.mem_smoothNumbers'] at hs
  push_neg at hs
  obtain ⟨q, hq, hdvd, hqz⟩ := hs
  have hqx : x < q := by
    by_contra! hh
    exact hband q hq (by omega) hh hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra! hkzero
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hqky : q * k ≤ y := by simpa only [← hk] using hmy
  have hkmax : k ≤ y / (x + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < x + 1)).mpr
    calc k * (x + 1) ≤ k * q := Nat.mul_le_mul_left _ hqx
         _ = q * k := Nat.mul_comm _ _
         _ ≤ y := hqky
  exact ⟨k, mem_Icc.mpr ⟨hkpos, hkmax⟩, q,
    Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hkpos).mpr hqky, hq⟩, hqx, hk.symm⟩

/-- Counting the two types by a union over the cofactor gives the finite prime-counting sum. -/
theorem band_card_le_smooth_add_pi (z x y : ℕ) :
    (bandSurvivors z x y).card ≤ (Nat.smoothNumbersUpTo y (z+1)).card +
      ∑ k ∈ Icc 1 (y / (x+1)), Nat.primeCounting (y / k) := by
  classical
  let K := Icc 1 (y / (x + 1))
  let A := fun k : ℕ => ((y / k).primesLE).image (fun q => q * k)
  have hs : bandSurvivors z x y ⊆ Nat.smoothNumbersUpTo y (z+1) ∪ K.biUnion A := by
    intro m hm
    rcases smooth_or_large_prime_mul hm with h | ⟨k, hk, q, hq, _, hqm⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨q, hq, hqm⟩⟩)
  calc
    _ ≤ (Nat.smoothNumbersUpTo y (z+1) ∪ K.biUnion A).card := card_le_card hs
    _ ≤ (Nat.smoothNumbersUpTo y (z+1)).card + (K.biUnion A).card := card_union_le _ _
    _ ≤ (Nat.smoothNumbersUpTo y (z+1)).card + ∑ k ∈ K, (A k).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro k _
      exact (Finset.card_image_le).trans_eq (Nat.primesLE_card_eq_primeCounting (y / k))

/-- Uniform Chebyshev bound on each cofactor summand, summed with the harmonic bound. -/
theorem prime_sum_le_harmonic {x y : ℕ} {C : ℝ} (hx : 1 < x) (hC : 0 ≤ C)
    (hpi : ∀ n : ℕ, x ≤ n → (Nat.primeCounting n : ℝ) ≤ C * n / Real.log n) :
    (∑ k ∈ Icc 1 (y / (x+1)), (Nat.primeCounting (y/k) : ℝ)) ≤
      C * y / Real.log x * (1 + Real.log (y / (x+1) : ℕ)) := by
  have hxpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  let K := y / (x+1)
  have hsum : ∀ k ∈ Icc 1 K, (Nat.primeCounting (y/k) : ℝ) ≤
      (C * y / Real.log x) * (k : ℝ)⁻¹ := by
    intro k hk
    obtain ⟨hk1, hkmax⟩ := mem_Icc.mp hk
    have hk0 : 0 < k := hk1
    have hkx : k * (x+1) ≤ y := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ x)).mp hkmax
    have hxt : x + 1 ≤ y / k :=
      (Nat.le_div_iff_mul_le hk0).mpr (by simpa [Nat.mul_comm] using hkx)
    have hxt' : x ≤ y / k := by omega
    have hlog : Real.log (x:ℝ) ≤ Real.log ((y/k : ℕ):ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxt')
    have hquot : ((y / k : ℕ) : ℝ) ≤ (y : ℝ) / k := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hk0 : (0:ℝ) < k)).mpr
      exact_mod_cast Nat.div_mul_le_self y k
    calc
      _ ≤ C * (↑(y/k : ℕ) : ℝ) / Real.log (↑(y/k : ℕ):ℝ) := hpi _ hxt'
      _ ≤ C * (↑(y/k : ℕ) : ℝ) / Real.log x :=
        div_le_div_of_nonneg_left (mul_nonneg hC (Nat.cast_nonneg _)) hxpos hlog
      _ ≤ C * ((y:ℝ)/k) / Real.log x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquot hC) hxpos.le
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hH : (∑ k ∈ Icc 1 K, (k:ℝ)⁻¹) ≤ 1 + Real.log K := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log K
  calc
    _ ≤ ∑ k ∈ Icc 1 K, (C * y / Real.log x) * (k : ℝ)⁻¹ := sum_le_sum hsum
    _ = (C * y / Real.log x) * ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hH
      (div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hxpos.le)

/-- No unspecified prime-counting input remains in the eventual band estimate. -/
theorem eventually_band_card_le :
    ∀ᶠ x : ℕ in atTop, ∀ z y : ℕ,
      ((bandSurvivors z x y).card : ℝ) ≤ ((Nat.smoothNumbersUpTo y (z+1)).card : ℝ) +
        (Real.log 4 + 1) * y / Real.log x * (1 + Real.log (y / (x+1) : ℕ)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop (⌈X⌉₊), eventually_ge_atTop (2:ℕ)] with x hx hx2
  intro z y
  have hpi : ∀ n : ℕ, x ≤ n → (Nat.primeCounting n : ℝ) ≤
      (Real.log 4 + 1) * n / Real.log n := by
    intro n hn
    have hXn : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hx.trans hn)
    simpa only [Nat.floor_natCast] using hX (n:ℝ) hXn
  have hC : 0 ≤ Real.log 4 + 1 := by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  calc
    _ ≤ ((Nat.smoothNumbersUpTo y (z+1)).card : ℝ) +
        ∑ k ∈ Icc 1 (y / (x+1)), (Nat.primeCounting (y/k) : ℝ) := by
           exact_mod_cast band_card_le_smooth_add_pi z x y
    _ ≤ _ := add_le_add le_rfl (prime_sum_le_harmonic (by omega : 1 < x) hC hpi)

/-- The +1 in the denominator absorbs the upward rounding in the power window. -/
theorem cofactor_log_le {x : ℕ} {ε : ℝ} (hx : 1 < x) (hε : 0 ≤ ε) :
    let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
    Real.log (y / (x+1) : ℕ) ≤ ε * Real.log x := by
  let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
  change Real.log (y / (x+1) : ℕ) ≤ ε * Real.log x
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hdpos : (0 : ℝ) < x + 1 := by positivity
  have hpow1 : 1 ≤ (x : ℝ)^ε := Real.one_le_rpow hx1 hε
  have hyceil : (y : ℝ) < (x : ℝ) ^ (1 + ε) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hxpos.le _)
  rw [Real.rpow_add hxpos, Real.rpow_one] at hyceil
  have hfloor : ((y / (x+1) : ℕ) : ℝ) ≤ (y : ℝ) / (x + 1) := by
    apply (le_div_iff₀ hdpos).mpr
    exact_mod_cast Nat.div_mul_le_self y (x+1)
  have hpow : ((y / (x+1) : ℕ) : ℝ) ≤ (x : ℝ)^ε :=
    hfloor.trans ((div_le_iff₀ hdpos).mpr (by nlinarith))
  by_cases hzero : y / (x+1) = 0
  · simpa only [hzero, Nat.cast_zero, Real.log_zero] using
      (mul_nonneg hε (Real.log_nonneg hx1))
  have hpos : (0:ℝ) < (y / (x+1) : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  exact (Real.log_le_log hpos hpow).trans_eq (Real.log_rpow hxpos ε)

/-- At the exact upward-rounded catalog window the nonsmooth contribution is bounded
by a uniform constant times y(ε+1/log x). -/
theorem eventually_ceil_band_card_le (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ,
      let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
      ((bandSurvivors z x y).card : ℝ) ≤ ((Nat.smoothNumbersUpTo y (z+1)).card : ℝ) +
        (Real.log 4 + 1) * y * (ε + 1 / Real.log x) := by
  filter_upwards [eventually_band_card_le, eventually_ge_atTop (2:ℕ)] with x h hx
  intro z
  let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
  change ((bandSurvivors z x y).card : ℝ) ≤ _
  have hxlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hc : 0 ≤ Real.log 4 + 1 := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hcof : Real.log (y / (x+1) : ℕ) ≤ ε * Real.log x :=
    cofactor_log_le (by omega : 1 < x) hε
  calc
    _ ≤ _ := h z y
    _ ≤ ((Nat.smoothNumbersUpTo y (z+1)).card : ℝ) +
        (Real.log 4 + 1) * y / Real.log x * (1 + ε * Real.log x) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcof)
        (div_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) hxlog.le))
    _ = _ := by field_simp [hxlog.ne']; ring

#print axioms band_card_le_smooth_add_pi
#print axioms eventually_band_card_le\n#print axioms eventually_ceil_band_card_le

end W106.RoughBand
