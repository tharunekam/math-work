import OMAReductions.R_Erdos1052_erdos_1052_R1
import OutsidePrimeBalance
import CommonFactorSplit
import EvenLevelSevenCollision

/-! Common divisors of the 53-component of a unitary perfect number,
and two obstructions to their being prime. -/

namespace UnitaryCommonSuccessors

open OutsidePrimeBalance

theorem elementary_iff_prime {p : ℕ} :
    ModThreeElementary.IsPrime p ↔ p.Prime := by
  constructor
  · intro hp
    refine Nat.prime_def_lt.mpr ⟨hp.1, ?_⟩
    intro d hd hdvd
    obtain ⟨k, hk⟩ := hdvd
    rcases hp.2 d k hk with h | h
    · exact h
    · simp [h] at hk
      omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro a b hab
    rcases (Nat.prime_def.mp hp).2 a ⟨b, hab⟩ with ha | ha
    · exact Or.inl ha
    · subst a
      have eq : p * 1 = p * b := by simpa only [Nat.mul_one] using hab
      exact Or.inr (Nat.eq_of_mul_eq_mul_left hp.pos eq).symm

private theorem balance_of_unitary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    Balance n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h

/-- Every odd multiplier at dyadic level k has the same divisor of n. -/
theorem common_dvd {n k t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (unique : Unique53 n)
    (exponent : n.factorization 53 = 2^k * t) (odd : Odd t) :
    (53^(2^k)+1)/2 ∣ n := by
  let x : ℕ := 53^(2^k)
  have xodd : Odd x := (show Odd (53 : ℕ) from ⟨26, by decide⟩).pow
  obtain ⟨u, hu⟩ := xodd
  have twice : 2*((x+1)/2) = x+1 := by omega
  have first : x+1 ∣ x^t+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  have second := single_dvd (balance_of_unitary h) (repeat_mem h.2.ne' unique)
  change 1 + 53 ^ n.factorization 53 ∣ 2*n at second
  rw [exponent, pow_mul, Nat.add_comm 1] at second
  change (x+1)/2 ∣ n
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [twice]
  exact first.trans second

theorem ordinary_components {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) : CompositeSuccessor.OrdinaryComponents n := by
  intro p prime p2 p53 divides
  have mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨elementary_iff_prime.mp prime, divides, h.2.ne'⟩
  simpa only [ordinary_eq h.2.ne' unique mem p2 p53] using
    single_dvd (balance_of_unitary h) mem

-- Identify Mathlib's monoid power with the Init power used by the modular certificate
-- before specializing either exponent to a concrete numeral.
local notation "initPow" =>
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem fermat_pow_eq (k : ℕ) :
    (53^(2^k)+1)/2 = (initPow 53 (initPow 2 k)+1)/2 := rfl

/-- At level 24 the common divisor cannot be prime, for any odd multiplier. -/
theorem level24_common_not_prime {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (exponent : n.factorization 53 = 2^24*t) (odd : Odd t) :
    ¬Nat.Prime ((53^(2^24)+1)/2) := by
  have three_simple : ¬9 ∣ n := fun hd =>
    (by decide : (3 : ℕ) ≠ 53) ((unique 3).mp ⟨by decide, by decide, hd⟩)
  intro hp
  have divides := common_dvd (k := 24) (t := t) h unique exponent odd
  rw [fermat_pow_eq 24] at divides hp
  exact CommonFactorSplit.common_factor_not_prime (ordinary_components h unique) three_simple
    divides (elementary_iff_prime.mpr hp)

/-- At any even level the binary exponent being six modulo twelve forces
the common divisor to be composite. -/
theorem even_level_common_not_prime {n i j t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (exponent : n.factorization 53 = 2^(2*j)*t) (odd : Odd t)
    (binary : n.factorization 2 = 12*i+6) :
    ¬ Nat.Prime ((53^(2^(2*j))+1)/2) := by
  have seven_simple : ¬49 ∣ n := fun hd =>
    (by decide : (7 : ℕ) ≠ 53) ((unique 7).mp ⟨by decide, by decide, hd⟩)
  have binary_mem' := binary_mem h.2.ne' (show n.factorization 2 % 4 = 2 by omega)
  have binary_dvd := single_dvd (balance_of_unitary h) binary_mem'
  change 1+2^(n.factorization 2) ∣ 2*n at binary_dvd
  rw [binary, Nat.add_comm 1] at binary_dvd
  intro hp
  apply EvenLevelSevenCollision.common_not_prime (i := i) (j := j) seven_simple
    binary_dvd (common_dvd h unique exponent odd) _ (elementary_iff_prime.mpr hp)
  intro p prime divides p2 p13 p53 d13
  have m : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨elementary_iff_prime.mp prime, divides, h.2.ne'⟩
  have m13 : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, d13, h.2.ne'⟩
  simpa only [ordinary_eq h.2.ne' unique m p2 p53,
    ordinary_eq h.2.ne' unique m13 (by decide) (by decide)] using
    pair_dvd (balance_of_unitary h) m m13 p13

end UnitaryCommonSuccessors
