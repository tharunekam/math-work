import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact supply of each low residual prime in the registered next-prime-11
balance. The seed-floor hypothesis comes from @alanaut24's reduction.
The special case with both 11 and 17 present has the prior bound 255 in
@Saevarl's PR 58439. -/
namespace MathFleet.W99.NextEleven

open scoped BigOperators

/-- The squarefree support product contains its member q exactly once. -/
private theorem support_multiplicity {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) {q : ℕ} (hq : q ∈ P) :
    (∏ p ∈ P, p).factorization q = 1 := by
  rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
  rw [Finset.sum_eq_single q]
  · exact (hp q hq).factorization_self
  · intro r hr hrq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hrq ((Nat.prime_dvd_prime_iff_eq (hp q hq) (hp r hr)).mp hd).symm
  · exact fun h => (h hq).elim

/-- Each q below the seed floor occurs exactly once across every successor.
This preserves the global product constraint when an individual q is
temporarily unmatched in a finite search prefix. -/
theorem low_prime_supply {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, p + 1) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p))
    (floor : ∀ p ∈ P, p ∣ 2 ^ a + 1 → 2 ^ 81 ≤ p)
    (hq : q ∈ P) (hlt : q < 2 ^ 81) :
    ∑ p ∈ P, (p + 1).factorization q = 1 := by
  have hqp := (hP q hq).1
  have hgt := (hP q hq).2
  have hseed : ¬ q ∣ 2 ^ a + 1 := fun d => (Nat.not_le_of_gt hlt) (floor q hq d)
  have hn2 : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hn3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h256 : ¬ q ∣ 256 := fun h =>
    hn2 (hqp.dvd_of_dvd_pow (show q ∣ 2 ^ 8 from h))
  have h243 : ¬ q ∣ 243 := fun h =>
    hn3 (hqp.dvd_of_dvd_pow (show q ∣ 3 ^ 5 from h))
  have h2a : ¬ q ∣ 2 ^ (a+1) := fun h => hn2 (hqp.dvd_of_dvd_pow h)
  have hu : (∏ p ∈ P, p+1) ≠ 0 := (Finset.prod_pos (fun p _ => Nat.succ_pos p)).ne'
  have hv : (∏ p ∈ P, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hP p hp).1.pos)).ne'
  have val := congrArg (fun n : ℕ => n.factorization q) E
  change (((2^a+1)*256)*(∏ p ∈ P,p+1)).factorization q =
    (((2^(a+1))*243)*(∏ p ∈ P,p)).factorization q at val
  rw [Nat.factorization_mul (by positivity) hu, Nat.factorization_mul (by positivity) hv,
      Nat.factorization_mul (a := 2^a+1) (by positivity) (by decide),
      Nat.factorization_mul (a := 2^(a+1)) (by positivity) (by decide)] at val
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hseed,
    Nat.factorization_eq_zero_of_not_dvd h256, Nat.factorization_eq_zero_of_not_dvd h2a,
    Nat.factorization_eq_zero_of_not_dvd h243, zero_add,
    Nat.factorization_prod_apply (g := fun p : ℕ => p+1) (fun p _ => Nat.succ_ne_zero p),
    support_multiplicity (fun p hp => (hP p hp).1) hq] using val

#print axioms low_prime_supply
end MathFleet.W99.NextEleven
