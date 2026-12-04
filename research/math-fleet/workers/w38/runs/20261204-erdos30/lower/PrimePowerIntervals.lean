import BoseChowlaField
import CyclicWindowLower
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Actual Sidon constructions give a lower bound in every interval from any
nearby prime power, including a prime power above its square root. -/

namespace W38.PrimePowerIntervals

theorem max_interval_mono {m n : ℕ} (hmn : m ≤ n) :
    Finset.maxSidonSubsetCard (Finset.Icc 1 m) ≤
      Finset.maxSidonSubsetCard (Finset.Icc 1 n) := by
  classical
  apply Finset.sup_mono
  intro s hs
  obtain ⟨hs, hsidon⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_, hsidon⟩
  intro a ha
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp hs ha)
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans hmn⟩

theorem finite_field_window (F : Type*) [Field F] [Finite F] (p L : ℕ)
    [Fact p.Prime] [CharP F p] (hL : L < (Nat.card F)^2) :
    Nat.card F * L ≤ ((Nat.card F)^2 - 1) * Finset.maxSidonSubsetCard (Finset.Icc 1 L) := by
  classical
  let : Fintype (FiniteField.Extension F p 2) := Fintype.ofFinite _
  obtain ⟨horder, S, _, hs, hcard⟩ := W38.BoseChowlaField.quadratic_ruler_data F p
  have hl : L ≤ Nat.card (Additive (FiniteField.Extension F p 2)ˣ) := by
    rw [horder]
    omega
  simpa only [horder, hcard] using W38.SingerWindows.cyclic_window_lower S hs L hl

theorem prime_power_window (p e N : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hN : N < (p^e)^2) :
    p^e * N ≤ ((p^e)^2 - 1) * Finset.maxSidonSubsetCard (Finset.Icc 1 N) := by
  let : Fact p.Prime := ⟨hp⟩
  have hN' : N < (Nat.card (GaloisField p e))^2 := by
    simpa only [GaloisField.card p e he] using hN
  simpa only [GaloisField.card p e he] using finite_field_window (GaloisField p e) p N hN'

/-- The signed lower deficit at every N is at most the distance to any specified
prime power. A lower or an upper prime power may be used. -/
theorem lower_deficit_le_prime_power_distance (p e N : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    Real.sqrt N - (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
      |(p^e : ℕ) - Real.sqrt N| := by
  let q := p^e
  let H := Finset.maxSidonSubsetCard (Finset.Icc 1 N)
  change Real.sqrt N - (H : ℝ) ≤ |(q : ℝ) - Real.sqrt N|
  have hq : 0 < q := pow_pos hp.pos _
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases h : q^2 ≤ N
  · have hH : q + 1 ≤ H :=
      (W38.BoseChowlaField.primePower_square_lower p e hp he).trans (max_interval_mono h)
    have hH' : (q : ℝ) ≤ H := by exact_mod_cast (show q ≤ H by omega)
    have hroot : (q : ℝ) ≤ Real.sqrt N :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast h)
    rw [abs_of_nonpos (sub_nonpos.mpr hroot)]
    linarith
  · have hN : N < q^2 := Nat.lt_of_not_ge h
    have hwindow : q * N ≤ (q^2 - 1) * H := prime_power_window p e N hp he hN
    have hraw : q * N ≤ q * (q * H) := by
      calc
        _ ≤ (q^2 - 1) * H := hwindow
        _ ≤ q^2 * H := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = _ := by rw [pow_two, Nat.mul_assoc]
    have hinteger : N ≤ q * H := Nat.le_of_mul_le_mul_left hraw hq
    have hreal : (N : ℝ) ≤ (q : ℝ) * H := by exact_mod_cast hinteger
    have hnear : Real.sqrt N ≤ (q : ℝ) :=
      (Real.sqrt_le_left hqr.le).mpr (by exact_mod_cast hN.le)
    have hquad := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hmul : (q : ℝ) * (2 * Real.sqrt N - q) ≤ q * (H : ℝ) := by
      nlinarith [sq_nonneg ((q : ℝ) - Real.sqrt N)]
    have hlinear : 2 * Real.sqrt N - (q : ℝ) ≤ H := by
      by_contra! bad
      exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left bad hqr)
    rw [abs_of_nonneg (sub_nonneg.mpr hnear)]
    linarith

end W38.PrimePowerIntervals
