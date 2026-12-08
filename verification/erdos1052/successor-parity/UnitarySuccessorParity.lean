import BinaryReservation
import SuccessorParity

/-! Successor valuations for the ordinary prime divisors of a unitary
perfect integer whose only repeated odd prime is 53. -/
namespace UnitarySuccessorParity

/-- The exponent of 2 in the entire number is unrestricted. -/
theorem successor_parity {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53)
    (hp : p.Prime) (pn : p ∣ n) (p2 : p ≠ 2) (p53 : p ≠ 53) (pm : p % 3 = 1) :
    ((p+1).factorization 2 + (p+1).factorization 53) % 2 = 1 :=
  SuccessorParity.odd_of_clean_successor pm fun _ hr rd r2 r53 =>
    BinaryReservation.clean_ordinary_successor h unique hp pn p2 p53 hr rd r2 r53

private theorem valuation_one {r m : ℕ} (hr : r.Prime) (hm : m ≠ 0)
    (h1 : r ∣ m) (h2 : ¬ r^2 ∣ m) : m.factorization r = 1 := by
  have lo := (hr.dvd_iff_one_le_factorization hm).mp h1
  have hi : ¬ 2 ≤ m.factorization r := fun he => h2 ((hr.pow_dvd_iff_le_factorization hm).mpr he)
  omega

/-- For any prime divisor congruent to one modulo twelve, the power of 53
in its successor has even exponent. -/
theorem even_valuation_at_seed {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53) (hq : q.Prime)
    (qn : q ∣ n) (m12 : q % 12 = 1) : (q+1).factorization 53 % 2 = 0 := by
  have par := successor_parity h unique hq qn (by omega) (by omega) (by omega)
  have a : (q+1).factorization 2 = 1 := valuation_one Nat.prime_two (by omega) (by omega)
    (by change ¬ 4 ∣ q+1; omega)
  omega

/-- A single residue test can rule out a proposed ordinary prime divisor,
independently of finding any prime factor of its successor. -/
theorem excluded_seed {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53) (hq : q.Prime)
    (m12 : q % 12 = 1) (d53 : 53 ∣ q+1) (s53 : ¬ 53^2 ∣ q+1) : ¬ q ∣ n := by
  intro qn
  have par := successor_parity h unique hq qn (by omega) (by omega) (by omega)
  have a : (q+1).factorization 2 = 1 := valuation_one Nat.prime_two (by omega) (by omega)
    (by change ¬ 4 ∣ q+1; omega)
  have b : (q+1).factorization 53 = 1 :=
    valuation_one (by decide : Nat.Prime 53) (by omega) d53 s53
  simp [a, b] at par

#print axioms successor_parity
#print axioms excluded_seed

end UnitarySuccessorParity
