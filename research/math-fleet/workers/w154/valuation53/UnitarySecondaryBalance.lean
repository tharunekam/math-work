import Mathlib.NumberTheory.Multiplicity
import Unitary53SecondExponent

/-! The exact contribution of the 53-component to the second repeated prime.
At the exceptional primary level the first factor contributes just one copy of
the secondary prime. All further copies are accounted for by the odd multiplier
or by other unitary components. -/
namespace UnitarySecondaryBalance

open scoped BigOperators

local notation "q₀" => (970157363036161 : ℕ)

private theorem multiplicity_one {p x : ℕ} (prime : p.Prime) (nonzero : x ≠ 0)
    (divides : p ∣ x) (square_free_at_p : ¬p^2 ∣ x) : x.factorization p = 1 := by
  have one := (prime.dvd_iff_one_le_factorization nonzero).mp divides
  have small : ¬2 ≤ x.factorization p :=
    fun ht => square_free_at_p ((prime.pow_dvd_iff_le_factorization nonzero).mpr ht)
  omega

private theorem seed_once : (53^8388608 + 1).factorization q₀ = 1 := by
  have prime := Unitary53Level23.seed_prime
  have div : q₀ ∣ 53^8388608 + 1 :=
    Repeated53Levels.dvd_pow_add_one_of_powMod 53 8388608 q₀ 6
      (by decide) (by decide) (by decide +kernel)
  have residue : 53^8388608 % q₀^2 = 252783321508631970833229516182 := by
    rw [← Repeated53Levels.powMod_eq (q₀^2) 53 6 8388608 (by decide)]
    decide +kernel
  have notSquare : ¬q₀^2 ∣ 53^8388608 + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, residue]
    decide +kernel
  exact multiplicity_one (x := 53^8388608 + 1) prime (Nat.succ_ne_zero (53^8388608))
    div notSquare

/-- The secondary prime divides the primary component to precisely one plus its
multiplicity in the odd part of the primary exponent. -/
theorem primary_multiplicity {t : ℕ} (odd : Odd t) :
    (53^(8388608*t) + 1).factorization q₀ = 1 + t.factorization q₀ := by
  have prime := Unitary53Level23.seed_prime
  let : Fact (Nat.Prime q₀) := ⟨prime⟩
  have div : q₀ ∣ 53^8388608 + 1 :=
    Repeated53Levels.dvd_pow_add_one_of_powMod 53 8388608 q₀ 6
      (by decide) (by decide) (by decide +kernel)
  have avoid : ¬q₀ ∣ 53^8388608 := fun hp =>
    (by decide : ¬q₀ ∣ 53) (prime.dvd_of_dvd_pow hp)
  have lifted := padicValNat.pow_add_pow (x := 53^8388608) (y := 1)
    (prime.odd_of_ne_two (by decide)) div avoid odd
  simp only [one_pow, ← pow_mul] at lifted
  have once := seed_once
  rw [Nat.factorization_def _ prime] at once
  rw [Nat.factorization_def _ prime, Nat.factorization_def _ prime, lifted, once]

/-- Product of all unitary components apart from the component on 53. -/
def otherComponents (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.erase 53, (1 + p^n.factorization p)

private theorem otherComponents_pos (n : ℕ) : 0 < otherComponents n :=
  Finset.prod_pos (fun p _ => by positivity)

/-- Exact allocation of the secondary exponent between the primary odd multiplier
and all other unitary components. -/
theorem balance {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 = 8388608*t) (odd : Odd t) :
    n.factorization q₀ = 1 + t.factorization q₀ + (otherComponents n).factorization q₀ := by
  have tpos : 0 < t := by obtain ⟨k, hk⟩ := odd; omega
  have member : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, ((show Nat.Prime 53 by decide).dvd_iff_one_le_factorization h.2.ne').mpr
      (by rw [level]; omega), h.2.ne'⟩
  have split : (1 + 53^n.factorization 53) * otherComponents n = 2*n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p^n.factorization p) member).trans
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
  have eq := congrArg (fun x : ℕ => x.factorization q₀) split
  change ((1 + 53^n.factorization 53) * otherComponents n).factorization q₀ =
    (2*n).factorization q₀ at eq
  rw [Nat.factorization_mul (by positivity) (otherComponents_pos n).ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬q₀ ∣ 2), zero_add,
    level, Nat.add_comm 1, primary_multiplicity odd] at eq
  exact eq.symm

/-- If the primary odd multiplier supplies no extra copy of q, at least 127
copies must occur in the remaining unitary components. -/
theorem outside_power {n t r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 = 8388608*t) (odd : Odd t)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = r)
    (cop : ¬q₀ ∣ t) : q₀^127 ∣ otherComponents n := by
  have res : n.factorization 53 % 16777216 = 8388608 := by
    rw [level]
    obtain ⟨j, hj⟩ := odd
    omega
  obtain ⟨_, sq, mult⟩ := Unitary53SecondExponent.second_exponent_multiple_128 h res cover
  have lower := (Unitary53Level23.seed_prime.pow_dvd_iff_le_factorization h.2.ne').mp sq
  have statement := balance h level odd
  rw [Nat.factorization_eq_zero_of_not_dvd cop] at statement
  apply (Unitary53Level23.seed_prime.pow_dvd_iff_le_factorization (otherComponents_pos n).ne').mpr
  omega

private theorem odd_half {b : ℕ} (e : ℕ) (one : b % 4 = 1) :
    (b^e+1)/2 ∣ b^e+1 ∧ ¬2 ∣ (b^e+1)/2 := by
  have hm : b ≡ 1 [MOD 4] := one
  have hpow := hm.pow e
  simp only [one_pow] at hpow
  change b^e % 4 = 1 at hpow
  exact ⟨⟨2, by omega⟩, by omega⟩

private theorem avoids_own_component {b n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (prime : b.Prime) (bn : b ∣ n) : ¬b ∣ b^(n.factorization b)+1 := by
  have pos := (prime.dvd_iff_one_le_factorization h.2.ne').mp bn
  intro dv
  have one := Nat.dvd_sub dv (dvd_pow_self b (show n.factorization b ≠ 0 by omega))
  exact prime.not_dvd_one (by simpa using one)

/-- The two exceptional unitary components have coprime odd parts. A shared odd
prime would occur twice in the unitary product, while neither base can divide
its own component. -/
theorem odd_components_coprime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (primary : 53 ∣ n) (secondary : q₀ ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = q₀) :
    Nat.Coprime ((53^(n.factorization 53)+1)/2) ((q₀^(n.factorization q₀)+1)/2) := by
  have bp : Nat.Prime 53 := by decide
  have qp := Unitary53Level23.seed_prime
  obtain ⟨left, oddLeft⟩ := odd_half (n.factorization 53) (by decide : 53 % 4 = 1)
  obtain ⟨right, _⟩ := odd_half (n.factorization q₀) (by decide : q₀ % 4 = 1)
  have parts := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1.pair_dvd h
    (Nat.mem_primeFactors.mpr ⟨bp, primary, h.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨qp, secondary, h.2.ne'⟩) (by decide : 53 ≠ q₀)
  apply Nat.coprime_of_dvd
  intro p prime dl dr
  have p2 : p ≠ 2 := fun eq => oddLeft (eq ▸ dl)
  have total : p^2 ∣ 2*n := by
    apply Dvd.dvd.trans _ parts
    simpa only [sq, Nat.add_comm 1] using mul_dvd_mul (dl.trans left) (dr.trans right)
  have forced := (((Nat.coprime_primes prime Nat.prime_two).mpr p2).pow_left 2).dvd_of_dvd_mul_left total
  rcases cover p prime p2 forced with eq | eq
  · subst p
    exact avoids_own_component (b := 53) h bp primary (dl.trans left)
  · subst p
    exact avoids_own_component (b := q₀) h qp secondary (dr.trans right)

end UnitarySecondaryBalance
