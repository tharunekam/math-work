import Mathlib

/-!
# Reduction of prime-power twists of character sums

A field of characteristic `p` identifies every root of unity of `p`-power
order with one. The perfect signed-support recurrence then detects exact
vanishing in characteristic zero from two vanishing reductions.
-/

open scoped BigOperators

namespace W34HallReduction

theorem exists_residue_ideal (R : Type*) [CommRing R] [Algebra.IsIntegral ℤ R]
    [FaithfulSMul ℤ R] (p : ℕ) [Fact p.Prime] :
    ∃ Q : Ideal R, Q.IsMaximal ∧ CharP (R ⧸ Q) p := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let _ : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := R) P
  let _ : Q.IsMaximal := hQ
  let _ : Q.LiesOver P := hQP
  refine ⟨Q, hQ, (CharP.charP_iff_prime_eq_zero (R := R ⧸ Q) Fact.out).mpr ?_⟩
  have hpP : (p : ℤ) ∈ P := Ideal.subset_span (Set.mem_singleton _)
  have hpQ := (Ideal.mem_of_liesOver Q P (p : ℤ)).mp hpP
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr hpQ
  simpa using hzero

theorem prime_power_root_reduces_to_one {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (φ : R →+* K)
    {z : R} {n : ℕ} (hz : z ^ (p ^ n) = 1) : φ z = 1 := by
  have h : (φ z - 1) ^ (p ^ n) = 0 := by
    rw [sub_pow_char_pow, one_pow, ← map_pow, hz, map_one, sub_self]
  by_contra hn
  exact (pow_ne_zero _ (sub_ne_zero.mpr hn)) h

theorem reduced_twisted_sum {ι R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (φ : R →+* K)
    (s : Finset ι) (u v : ι → R) {n : ℕ}
    (hu : ∀ a ∈ s, u a ^ (p ^ n) = 1) (k : ℕ) :
    φ (∑ a ∈ s, (u a * v a) ^ k) = φ (∑ a ∈ s, v a ^ k) := by
  simp only [map_sum, map_pow, map_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [prime_power_root_reduces_to_one φ (hu a ha), one_mul]

theorem vanish_of_reduced_recurrence {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    {p m : ℕ} [CharP K p] (φ : R →+* K) (hp : p ≠ 2) (hm : p ∣ m)
    {x y x' y' : R} (hx : φ x = 0) (hy : φ y = 0)
    (hrec : x ≠ 0 → y*y' = (x*x' - (2*(m:R)-2))^2) : x = 0 := by
  by_contra h
  have he := congrArg φ (hrec h)
  have hm0 : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).mpr hm
  have h2 : (2:K) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two hp)
  simp only [map_mul, map_pow, map_sub, map_ofNat, map_natCast, hx, hy, hm0,
    mul_zero, zero_mul, zero_sub, neg_neg] at he
  exact (pow_ne_zero 2 h2) he.symm

end W34HallReduction
