import Level18CrossSeed
import Level18OddCofactorArithmetic

/-!
# Odd-cofactor divisibility exclusions at dyadic level eighteen

The original cross-seed certificates exclude 23 middle residues for the exponent
of the unique repeated odd prime 53. For an odd cofactor, the previously proved
scaled-residue equivalence turns those exclusions into nondivisibility.

This application preserves the original unitary-perfect and unique-repeated-prime
hypotheses. The certificate and arithmetic proofs retain their original authorship.
Application: sess-20261211-2243-7759.
-/

namespace Level18CrossSeed

/-- The original 23 residue exclusions are exactly the corresponding odd-cofactor
nondivisibility statements, without any further arithmetic assumptions. -/
theorem exclusions_iff_not_dvd {n t : ℕ} (ht : t % 2 = 1)
    (he : n.factorization 53 = 262144 * t) :
    (∀ d ∈ forbiddenDivisors,
      n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d) ↔
    ∀ d ∈ forbiddenDivisors, ¬ d ∣ t := by
  constructor
  · intro h d hd hdt
    apply h d hd
    rw [he]
    exact (middle_residue_iff_dvd (a := 262144) (by decide) ht d).mpr hdt
  · intro h d hd hres
    apply h d hd
    apply (middle_residue_iff_dvd (a := 262144) (by decide) ht d).mp
    rw [← he]
    exact hres

/-- None of the 23 cross-seed divisors divides the odd cofactor of the exponent
of 53 in a unitary-perfect number whose unique repeated odd prime is 53. -/
theorem forbidden_not_dvd {n t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (ht : t % 2 = 1) (he : n.factorization 53 = 262144 * t) :
    ∀ d ∈ forbiddenDivisors, ¬ d ∣ t :=
  (exclusions_iff_not_dvd ht he).mp (exclusions hu uniq)

end Level18CrossSeed
