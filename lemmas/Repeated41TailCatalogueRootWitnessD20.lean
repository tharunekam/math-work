import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Repeated41Tail1913Structure
import Repeated41Tail1913Certificates

namespace Repeated41TailCatalogueRootWitnessD20

open Repeated41Tail1913Structure Repeated41Tail1913Certificates Repeated41Tail1913Lucas
open Repeated41TailRows

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- At a prime index above 5, the binary component has exactly one factor of 5. -/
theorem single_five {d : ℕ} (prime : d.Prime) (large : 5 < d) :
    5 ∣ 4 ^ d + 1 ∧ ¬25 ∣ 4 ^ d + 1 := by
  have h2 : ¬2 ∣ d := fun h => ((Nat.dvd_prime prime).mp h).elim (by omega) (by omega)
  have h5 : ¬5 ∣ d := fun h => ((Nat.dvd_prime prime).mp h).elim (by omega) (by omega)
  have classes : d % 10 = 1 ∨ d % 10 = 3 ∨ d % 10 = 7 ∨ d % 10 = 9 := by omega
  have period : 4 ^ (10 * (d / 10)) % 25 = 1 := by
    rw [pow_mul, Nat.pow_mod, show 4 ^ 10 % 25 = 1 by decide, one_pow]
    decide
  have split : d = 10 * (d / 10) + d % 10 := by omega
  have value : (4 ^ d + 1) % 25 = ((4 ^ (d % 10)) % 25 + 1) % 25 := by
    calc
      _ = ((4 ^ (10 * (d / 10)) * 4 ^ (d % 10)) + 1) % 25 := by rw [← pow_add, ← split]
      _ = _ := by rw [Nat.add_mod, Nat.mul_mod, period, one_mul, Nat.mod_mod, show 1 % 25 = 1 by decide]
  rcases classes with h | h | h | h <;> rw [h] at value <;> norm_num at value <;> omega

/-- Every prime index at least 2657 has a prime divisor of its binary component other than 5. -/
theorem exists_nonfive_root {d : ℕ} (prime : d.Prime) (large : 2657 ≤ d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p ∣ 4 ^ d + 1 := by
  obtain ⟨five, no25⟩ := single_five prime (by omega)
  obtain ⟨n, hn⟩ := five
  have lo : 16 ≤ 4 ^ d :=
    (by decide : 16 ≤ 4 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨p, hp, factor⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  refine ⟨p, hp, ?_, dvd_trans factor (hn ▸ dvd_mul_left n 5)⟩
  intro eq
  subst p
  apply no25
  obtain ⟨k, hk⟩ := factor
  exact ⟨k, by omega⟩

private theorem c2 : ByDivisors 2 := trialPrime_sound (p := 2) (by decide +kernel)
private theorem c5 : ByDivisors 5 := trialPrime_sound (p := 5) (by decide +kernel)
private theorem c3 : ByDivisors 3 := trialPrime_sound (p := 3) (by decide +kernel)
private theorem c1459 : ByDivisors 1459 := trialPrime_sound (p := 1459) (by decide +kernel)
private theorem c61 : ByDivisors 61 := trialPrime_sound (p := 61) (by decide +kernel)
private theorem c173 : ByDivisors 173 := trialPrime_sound (p := 173) (by decide +kernel)
private theorem c21107 : ByDivisors 21107 :=
  certify 21107 2 [(2, 1), (61, 1), (173, 1)]
    (by decide) (by decide) (by rfl) (by rfl) (knownCons c2 (knownCons c61 (knownCons c173 knownNil))) (by rfl)

private theorem c61590227 : ByDivisors 61590227 :=
  certify 61590227 2 [(2, 1), (1459, 1), (21107, 1)]
    (by decide) (by decide) (by rfl) (by rfl) (knownCons c2 (knownCons c1459 (knownCons c21107 knownNil))) (by rfl)

private theorem c369541363 : ByDivisors 369541363 :=
  certify 369541363 2 [(2, 1), (3, 1), (61590227, 1)]
    (by decide) (by decide) (by rfl) (by rfl) (knownCons c2 (knownCons c3 (knownCons c61590227 knownNil))) (by rfl)

/-- The exceptional index itself is prime, by the same Lucas certificate chain. -/
theorem prime369541363 : Nat.Prime 369541363 := Nat.prime_def.mpr c369541363

private theorem c14781654521 : ByDivisors 14781654521 :=
  certify 14781654521 3 [(2, 3), (5, 1), (369541363, 1)]
    (by decide) (by decide) (by rfl) (by rfl) (knownCons c2 (knownCons c5 (knownCons c369541363 knownNil))) (by rfl)


private theorem dvd_of_loop {q d bits : ℕ} (enough : d < 2 ^ bits) (big : 1 < q)
    (checked : powLoop q 4 bits d = q - 1) : q ∣ 4 ^ d + 1 := by
  have rem := (powLoop_correct q 4 bits d enough).symm.trans checked
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, rem, Nat.mod_eq_of_lt big, show q - 1 + 1 = q by omega, Nat.mod_self]

private theorem collision_of_loop {u d q bits : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (admissible : Admissible q) (enough : d < 2 ^ bits) (big : 1 < q)
    (checked : powLoop q 4 bits d = q - 1) (anchor : 3 ∣ q + 1) : ¬d ∣ u :=
  collision_excludes laws admissible (dvd_of_loop enough big checked) (Or.inl anchor)

/-- The unique exceptional large catalogue index is forbidden by a different prime root:
14781654521 supplies a second copy of the distinguished prime 3. -/
theorem exclude369541363 {u : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary) :
    ¬369541363 ∣ u :=
  collision_of_loop (u := u) (d := 369541363) (q := 14781654521) (bits := 30)
    laws ⟨c14781654521, by decide⟩ (by decide) (by decide) (by decide +kernel) (by decide)

#print axioms prime369541363
#print axioms single_five
#print axioms exists_nonfive_root
#print axioms exclude369541363
end Repeated41TailCatalogueRootWitnessD20
