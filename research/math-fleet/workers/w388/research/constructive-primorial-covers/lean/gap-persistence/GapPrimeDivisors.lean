prelude
import GapLists

namespace W388GapPersistence

/-- The divisor characterization of an odd prime is sufficient to preserve
    every old gap. The bound and coprimality constraints on auxiliary
    residues follow here from that characterization. -/
theorem lift_of_prime_divisors {m q a b : Nat} (old : IsGap m a b)
    (odd : 3 ≤ q) (divisors : ∀ d, d ∣ q → d=1 ∨ d=q) (fresh : ¬ q ∣ m) :
    ∃ i, i ≤ 2 ∧ IsGap (m*q) (a+i*m) (b+i*m) := by
  have unit : ∀ x, (¬ q ∣ x) → q.Coprime x := by
    intro x hx
    rcases divisors (q.gcd x) (Nat.gcd_dvd_left q x) with one | same
    · exact one
    · have divides := Nat.gcd_dvd_right q x
      rw [same] at divides
      exact (hx divides).elim
  have cop_two : q.Coprime 2 := unit 2 (fun h => by
    have small := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  have cop_prod := cop_two.mul_right (unit m fresh)
  exact three_copy_lift old odd fresh
    (fun h => by have one := cop_prod.eq_one_of_dvd h; omega) unit

#print axioms lift_of_prime_divisors

end W388GapPersistence
