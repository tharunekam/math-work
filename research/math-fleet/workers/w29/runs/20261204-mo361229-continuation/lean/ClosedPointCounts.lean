module

public import ClosedPointDegree
public import FiniteExtensions

@[expose] public section

namespace ProfiniteDomain.ClosedPointCounts

open ProfiniteDomain.ClosedPointDegree

theorem finite_degree_stratum (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (n : ℕ) :
    Finite {m : MaximalSpectrum A // degree k A m = n} := by
  classical
  by_cases hn : n = 0
  · subst n
    haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
      ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
    infer_instance
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, _hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    exact (card_degree_le_points k A K n hdegree).1

theorem card_degree_zero (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 0} = 0 := by
  classical
  haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
    ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
  letI := Fintype.ofFinite {m : MaximalSpectrum A // degree k A m = 0}
  simp [Nat.card_eq_fintype_card]

/-- A uniform point bound over all finite extensions bounds every actual
closed-point degree stratum, with the same exponent and constant. -/
theorem degree_count_upper (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ M * Nat.card k ^ (n * d) := by
  by_cases hn : n = 0
  · subst n
    rw [card_degree_zero k A]
    exact Nat.zero_le _
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    calc
      _ ≤ Nat.card (A →ₐ[k] K) := (card_degree_le_points k A K n hdegree).2
      _ ≤ M * Nat.card K ^ d := pointBound K
      _ = _ := by rw [hcard, pow_mul]

/-- The leading-dimensional normalization of the actual closed-point degree count. -/
noncomputable def coefficient (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (d n : ℕ) : ℝ :=
  (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) /
    ((Nat.card k : ℝ) ^ d) ^ n

theorem coefficient_zero (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) : coefficient k A d 0 = 0 := by
  simp only [coefficient, card_degree_zero k A, Nat.cast_zero, zero_div]

theorem coefficient_one (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d : ℕ) :
    coefficient k A d 1 = (Nat.card (A →ₐ[k] k) : ℝ) / (Nat.card k : ℝ) ^ d := by
  simp only [coefficient, card_degree_one k A, pow_one]

theorem coefficient_bounds (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    0 ≤ coefficient k A d n ∧ coefficient k A d n ≤ (M : ℝ) := by
  have hq : 0 < (Nat.card k : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hd : 0 < ((Nat.card k : ℝ) ^ d) ^ n := pow_pos (pow_pos hq d) n
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_iff₀ hd).2 ?_⟩
  have h : (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) ≤
      (M : ℝ) * (Nat.card k : ℝ) ^ (n * d) := by
    exact_mod_cast degree_count_upper k A d M pointBound n
  have hp : (Nat.card k : ℝ) ^ (n * d) = ((Nat.card k : ℝ) ^ d) ^ n := by
    rw [Nat.mul_comm n d, pow_mul]
  rwa [hp] at h

/-- An actual closed-point norm weight is exactly the geometric weight at its
positive residue extension degree. -/
theorem residue_weight_eq (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (s : ℝ) (m : MaximalSpectrum A) :
    (Nat.card (A ⧸ m.1) : ℝ) ^ s =
      ((Nat.card k : ℝ) ^ s) ^ degree k A m := by
  rw [residue_card_eq k A m, Nat.cast_pow]
  exact (Real.rpow_pow_comm (Nat.cast_nonneg _) s (degree k A m)).symm

/-- Normalizing the count cancels precisely the leading-dimensional part of the
actual residue-norm exponent. -/
theorem coefficient_weight (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d n : ℕ) (t : ℝ) :
    (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) *
        ((Nat.card k : ℝ) ^ (-((d : ℝ) + 1 + t))) ^ n =
      coefficient k A d n * ((Nat.card k : ℝ) ^ (-(1 + t))) ^ n := by
  let q := (Nat.card k : ℝ)
  have hq : 0 < q := by
    change 0 < (Nat.card k : ℝ)
    exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hscale : q ^ d * q ^ (-((d : ℝ) + 1 + t)) = q ^ (-(1 + t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq]
    congr 1
    ring
  have hden : (q ^ d) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero d hq.ne')
  change _ * (q ^ (-((d : ℝ) + 1 + t))) ^ n =
    _ / (q ^ d) ^ n * (q ^ (-(1 + t))) ^ n
  rw [← hscale, mul_pow, ← mul_assoc, div_mul_cancel₀ _ hden]

end ProfiniteDomain.ClosedPointCounts
