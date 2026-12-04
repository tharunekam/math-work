module

public import ClosedPointCounts
public import DegreeMass

@[expose] public section

namespace ProfiniteDomain.ClosedPointFiberMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

/-- Uniform point bounds over all finite extensions, together with a square-root
relative error over the coefficient field, imply the required estimate for the
sum over the actual closed residue fields of this fiber. -/
theorem actual_fiber_mass_error (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (C t : ℝ)
    (hC : 0 ≤ C) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d)
    (firstDegreeError :
      |(Nat.card (A →ₐ[k] k) : ℝ) / (Nat.card k : ℝ) ^ d - 1| ≤
        C * (Nat.card k : ℝ) ^ (-(1 / 2 : ℝ))) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) ∧
    |(∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) -
      (Nat.card k : ℝ) ^ (-(1 + t))| ≤
        C * (Nat.card k : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-2 : ℝ) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + t))
  let y := q ^ (-((d : ℝ) + 1 + t))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have ha : ∀ n, 0 ≤ a n ∧ a n ≤ (M : ℝ) :=
    coefficient_bounds k A d M pointBound
  have ha0 : a 0 = 0 := coefficient_zero k A d
  have ha1 : |a 1 - 1| ≤ C * q ^ (-(1 / 2 : ℝ)) := by
    simpa only [a, coefficient_one k A d] using firstDegreeError
  obtain ⟨hs, herr⟩ := DegreeMass.normalized_coefficients_error q t C (M : ℝ)
    hq ht hC (Nat.cast_nonneg M) a ha ha0 ha1
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n t
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t)) = y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + t)) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_⟩
  rw [hsum']
  exact herr

end ProfiniteDomain.ClosedPointFiberMass
