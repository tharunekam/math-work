import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.ByContra

namespace A154258.FortyMillion

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev shift (s t : Nat) := Nat.fib s + Nat.fib t ^ 2

/-- One proper divisor for each smaller-shift residual, indexed by 15s+t. -/
private def divisors : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 2203, 2, 2, 53, 2, 2, 11, 2, 2, 11, 2, 2,
  0, 0, 3, 2, 13, 3, 2, 3, 43, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 7, 2, 2, 17, 2, 2, 5, 2, 2, 3, 2, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 7, 2, 2,
  0, 0, 3, 2, 491, 3, 2, 3, 5, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 491, 2, 2, 7, 2, 2, 5, 2, 2, 5, 2, 2,
  0, 0, 2, 41, 2, 2, 3329, 2, 2, 37, 2, 2, 3, 2, 2,
  0, 0, 7, 2, 89, 5, 2, 7, 11, 2, 5, 11, 2, 19, 7,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 7, 2, 2, 23, 2, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 7, 2, 2,
  0, 0, 11, 2, 3, 5, 2, 1289, 3, 2, 5, 11, 2, 17, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 5, 2, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 17, 2, 0,
  0, 0, 17, 2, 5, 13, 2, 5, 13, 2, 1117, 179, 2, 5, 0,
  0, 0, 2, 241, 2, 2, 13, 2, 2, 13, 2, 2, 3, 2, 0,
  0, 0, 2, 29, 2, 2, 5653, 2, 2, 17, 2, 2, 4993, 2, 0,
  0, 0, 13, 2, 43, 5, 2, 17, 17, 2, 5, 17, 2, 13, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 11, 2, 0,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 17, 2, 2, 3, 2, 0,
  0, 0, 3, 2, 7, 3, 2, 3, 11, 2, 3, 3, 2, 3, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 11, 2, 0,
  0, 0, 2, 17, 2, 2, 7, 2, 2, 7, 2, 2, 29, 2, 0,
  0, 0, 5, 2, 3, 193, 2, 163, 3, 2, 29, 5, 2, 13, 0,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 7, 2, 2, 293, 2, 0,
  0, 0, 2, 719, 2, 2, 7, 2, 2, 5, 2, 2, 5, 0, 0]

private def row (s t : Nat) : Prop :=
  1 < s → 1 < t →
    ((shift s t < 142273 →
      let d := divisors[15*s+t]?.getD 0
      let q := 39352194 - shift s t
      1 < d ∧ d < q ∧ q % d = 0) ∧
    (shift s t = 142273 → s = 12 ∧ t = 14))

private instance (s t : Nat) : Decidable (row s t) := by
  unfold row
  infer_instance

private theorem rows : ∀ s : Fin 27, ∀ t : Fin 15, row s.val t.val := by
  decide +kernel

private theorem coordinates {s t : Nat} (h : shift s t ≤ 142273) : s < 27 ∧ t < 15 := by
  change Nat.fib s + Nat.fib t ^ 2 ≤ 142273 at h
  constructor
  · by_contra! large
    have bound := Nat.fib_mono large
    rw [show Nat.fib 27 = 196418 by decide +kernel] at bound
    omega
  · by_contra! large
    have bound := Nat.pow_le_pow_left (Nat.fib_mono large) 2
    rw [show Nat.fib 15 ^ 2 = 372100 by decide +kernel] at bound
    omega

/-- Every prime representation has Fibonacci cost at least 142273. -/
theorem least_shift {p s t : Nat} (prime : Nat.Prime p) (hs : 1 < s) (ht : 1 < t)
    (sum : p + Nat.fib s + Nat.fib t ^ 2 = 39352194) :
    142273 ≤ Nat.fib s + Nat.fib t ^ 2 := by
  by_contra! lower
  obtain ⟨bs,bt⟩ := coordinates (Nat.le_of_lt lower)
  have factors := ((rows ⟨s,bs⟩ ⟨t,bt⟩ hs ht).1 lower)
  let d := divisors[15*s+t]?.getD 0
  have eq : 39352194 - shift s t = p := by unfold shift; omega
  change 1 < d ∧ d < 39352194 - shift s t ∧ (39352194 - shift s t) % d = 0 at factors
  rw [eq] at factors
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero factors.2.2)
    factors.1 factors.2.1 prime

/-- The minimum determines the prime and both Fibonacci indices uniquely. -/
theorem unique_minimizer {p s t : Nat} (hs : 1 < s) (ht : 1 < t)
    (sum : p + Nat.fib s + Nat.fib t ^ 2 = 39352194)
    (cost : Nat.fib s + Nat.fib t ^ 2 = 142273) :
    p = 39209921 ∧ s = 12 ∧ t = 14 := by
  obtain ⟨bs,bt⟩ := coordinates (show shift s t ≤ 142273 from le_of_eq cost)
  have pair := (rows ⟨s,bs⟩ ⟨t,bt⟩ hs ht).2 cost
  exact ⟨by omega, pair⟩

/-- Exact modular division of the full 80 by 80 square covers every trial divisor. -/
theorem prime_39209921 : Nat.Prime 39209921 := by
  have grid : ∀ i j : Fin 80, 2 ≤ 80*i.val+j.val → 39209921 % (80*i.val+j.val) ≠ 0 := by
    decide +kernel
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, ?_⟩
  intro d lower upper divides
  rw [show Nat.sqrt 39209921 = 6261 by decide +kernel] at upper
  have hi : d / 80 < 80 := by omega
  have hj : d % 80 < 80 := Nat.mod_lt _ (by decide)
  have recover : 80*(d/80)+d%80 = d := by omega
  have r := grid ⟨d/80,hi⟩ ⟨d%80,hj⟩
  change 2 ≤ 80*(d/80)+d%80 → 39209921 % (80*(d/80)+d%80) ≠ 0 at r
  rw [recover] at r
  exact r lower (Nat.mod_eq_zero_of_dvd divides)

/-- Exact pointwise threshold in the original odd-prime representation. -/
theorem original_point_budget (cap : Nat) :
    (∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 ≤ cap ∧
      p + Nat.fib s + Nat.fib t ^ 2 = 39352194) ↔ 142273 ≤ cap := by
  constructor
  · rintro ⟨p,s,t,prime,_,hs,ht,_,cost,sum⟩
    exact (least_shift prime hs ht sum).trans cost
  · intro cap_ok
    refine ⟨39209921,12,14,prime_39209921,⟨19604960,by decide⟩,by decide,by decide,
      Or.inr ⟨188,by decide +kernel⟩,?_,by decide +kernel⟩
    exact le_trans (by decide +kernel : Nat.fib 12 + Nat.fib 14 ^ 2 ≤ 142273) cap_ok

#print axioms least_shift
#print axioms unique_minimizer
#print axioms prime_39209921
#print axioms original_point_budget

end A154258.FortyMillion
