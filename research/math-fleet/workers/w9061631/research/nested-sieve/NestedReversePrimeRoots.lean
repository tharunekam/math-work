import NestedCompleteSpectrum

/-! Pointwise descriptions of the least multiplier for divisor four and
prime multipliers for the reverse nested exclusion at any fixed divisor. -/

namespace SierpinskiNestedEscape

/-- The least positive multiplier is precisely the least prime in the
indicated residue class dividing the cofactor. -/
theorem leastFourWitness_iff_least_prime_dvd {p q : ℕ} (base : p%20=1) :
    leastFourWitness p q ↔
      q.Prime ∧ q%4=3 ∧ q ∣ (p+4)/5 ∧
      ∀ r : ℕ, r.Prime → r%4=3 → r ∣ (p+4)/5 → q≤r := by
  classical
  constructor
  · intro h
    obtain ⟨prime,res⟩ := leastFourWitness_prime base h
    obtain ⟨_,div⟩ := (fourWitness_iff base).mp h.1
    refine ⟨prime,res,div,?_⟩
    intro r _ rr rd
    exact h.2 r ((fourWitness_iff base).mpr ⟨rr,rd⟩)
  · rintro ⟨_,res,div,leastPrime⟩
    have witness := (fourWitness_iff base).mpr ⟨res,div⟩
    have ex : ∃ u : ℕ, fourWitness p u := ⟨q,witness⟩
    have first : leastFourWitness p (Nat.find ex) :=
      ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
    obtain ⟨fp,fr⟩ := leastFourWitness_prime base first
    have fd := ((fourWitness_iff base).mp first.1).2
    exact ⟨witness,fun u hu => (leastPrime _ fp fr fd).trans (first.2 u hu)⟩

/-- On a reduced input progression modulo d, each prime q in the prescribed
inverse progression that divides p+d supplies a positive multiplier q. -/
theorem reverse_witness_of_prime_root {p d a q : ℕ} (pBase : p%5=1)
    (dBase : d%5=4) (pClass : p ≡ a [MOD d])
    (inverse : d ∣ q*a+1) (prime : q.Prime) (different : q≠5)
    (root : q ∣ p+d) :
    0<q ∧ 0<d ∧ d ∣ q*p+1 ∧ 5*q ∣ p+d := by
  have five : 5 ∣ p+d := by omega
  have cop : Nat.Coprime 5 q :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by
      intro divides
      have eqn := (Nat.dvd_prime prime).mp divides
      rcases eqn with h|h <;> omega)
  have same := (pClass.mul_left q).add_right 1
  exact ⟨prime.pos,by omega,
    Nat.modEq_zero_iff_dvd.mp (same.trans (Nat.modEq_zero_iff_dvd.mpr inverse)),
    cop.mul_dvd_of_dvd_of_dvd five root⟩

/-- Different divisors below q give different excluded roots at q. This
allows the arithmetic sieve to add their local contributions. -/
theorem reverse_prime_root_disjoint {p d e q : ℕ} (dSmall : d<q)
    (eSmall : e<q) (rootD : q ∣ p+d) (rootE : q ∣ p+e) : d=e := by
  have eqn := (Nat.modEq_zero_iff_dvd.mpr rootD).trans
    (Nat.modEq_zero_iff_dvd.mpr rootE).symm
  have reduced := Nat.ModEq.add_left_cancel' p eqn
  change d%q=e%q at reduced
  simpa only [Nat.mod_eq_of_lt dSmall,Nat.mod_eq_of_lt eSmall] using reduced

end SierpinskiNestedEscape
