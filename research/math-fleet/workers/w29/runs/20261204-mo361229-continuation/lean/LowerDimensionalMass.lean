module

public import ClosedPointCounts
public import DegreeMass

@[expose] public section

namespace ProfiniteDomain.LowerDimensionalMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

theorem positive_geometric_bound (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0) :
    Summable (fun n : ℕ => a n * x ^ n) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ n) ∧
      (∑' n : ℕ, a n * x ^ n) ≤ 2 * M * x := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  have hgeom : Summable (fun n : ℕ => M * x ^ (n + 1)) := by
    simpa only [pow_succ] using
      ((summable_geometric_of_norm_lt_one hnorm).mul_right x).mul_left M
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  refine ⟨hs, tsum_nonneg (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n)), ?_⟩
  calc
    _ = ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
      have h := hs.sum_add_tsum_nat_add 1
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, ha0, zero_mul] using h.symm
    _ ≤ ∑' n : ℕ, M * x ^ (n + 1) :=
      ((summable_nat_add_iff 1).2 hs).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (ha (n + 1)).2 (pow_nonneg hx _)) hgeom
    _ = M * ((1 - x)⁻¹ * x) := by
      simp_rw [pow_succ]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
    _ ≤ M * (2 * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hx) hM
    _ = _ := by ring

/-- One extra norm power makes a finite-field fiber uniformly bounded by a
square-norm majorant. This estimate needs only a point upper bound. -/
theorem actual_fiber_mass_bound (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (t : ℝ) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    0 ≤ (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ≤
        2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-2 : ℝ) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + (1 + t)))
  let y := q ^ (-((d : ℝ) + 1 + (1 + t)))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨hs, hs0, hsbound⟩ := positive_geometric_bound x (M : ℝ) hx hxhalf
    (Nat.cast_nonneg M) a (coefficient_bounds k A d M pointBound) (coefficient_zero k A d)
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n (1 + t)
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t))) =
        y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + (1 + t))) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_, ?_⟩
  · rw [hsum']
    exact hs0
  · rw [hsum']
    exact hsbound.trans
      (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) (Nat.cast_nonneg M)))

end ProfiniteDomain.LowerDimensionalMass
