import lemmas.SunPrimeOrder062e
import lemmas.SunPrimeOrderData062e

/-!
# Row-indexed prime obstructions for the original Sun sieve

Session: sess-20261210-0106-062e. This module joins this session's generic
unit/order semantics to the exact 575-row table from the prime-order
peeling argument of sess-20261208-1450-91c7b2. Original mathematical
attribution is preserved.

Candidate status: awaiting the pinned Lean 4.33.1 / Mathlib 0df444a3
compiler and named axiom audits. These are finite-prime support lemmas;
no counting, CRT assembly, registered H2, or root theorem is asserted.
-/

namespace SunPrimeOrderBridge062e

/-- The fixed-prime bad-exponent equation, with ring subtraction. -/
def Bad (p α n β d b : ℕ) : Prop :=
  (α : ZMod p) * (9 : ZMod p) ^ b =
    (n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d

/-- Every listed prime is coprime to the base 9. -/
theorem row_not_dvd_nine {p m : ℕ}
    (hr : (p, m) ∈ SunPrimeOrderData062e.rows) : ¬ p ∣ 9 := by
  have hs := SunPrimeOrderData062e.rows_sound (p, m) hr
  have hlo : 7 ≤ p := hs.2.1
  intro hd
  have h3 : p ∣ 3 :=
    (hs.1.dvd_mul.mp (show p ∣ 3 * 3 from hd)).elim id id
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) h3
  omega

/-- Both parity-compatible first coefficients are units at every
prime appearing in the table. -/
theorem row_not_dvd_coefficient {p m α : ℕ}
    (hr : (p, m) ∈ SunPrimeOrderData062e.rows)
    (hα : α = 1 ∨ α = 4) : ¬ p ∣ α := by
  have hlo : 7 ≤ p := (SunPrimeOrderData062e.rows_sound (p, m) hr).2.1
  intro hd
  rcases hα with rfl | rfl
  · have hle : p ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  · have hle : p ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega

/-- Every literal table modulus is the positive actual order of 9. -/
theorem row_order_positive {p m : ℕ}
    (hr : (p, m) ∈ SunPrimeOrderData062e.rows) :
    0 < m ∧ orderOf (9 : ZMod p) = m := by
  have hs := SunPrimeOrderData062e.rows_sound (p, m) hr
  have hpos := SunPrimeOrder062e.orderOf_pos_of_prime_not_dvd
    hs.1 (row_not_dvd_nine hr)
  have horder : orderOf (9 : ZMod p) = m := hs.2.2.2.2
  subst m
  exact ⟨hpos, rfl⟩

/-- At a listed prime, the original bad-exponent condition is empty
or exactly one unique class modulo the literal certified row modulus. -/
theorem row_bad_empty_or_unique_residue {p m α : ℕ}
    (hr : (p, m) ∈ SunPrimeOrderData062e.rows)
    (hα : α = 1 ∨ α = 4) (n β d : ℕ) :
    (∀ b : ℕ, ¬ Bad p α n β d b) ∨
      ∃! c : Fin m,
        ∀ b : ℕ, Bad p α n β d b ↔ b % m = c.val := by
  have hs := SunPrimeOrderData062e.rows_sound (p, m) hr
  have h := SunPrimeOrder062e.prime_badExponent_empty_or_unique_residue
    hs.1 (row_not_dvd_nine hr) (row_not_dvd_coefficient hr hα) n β d
  have horder : orderOf (9 : ZMod p) = m := hs.2.2.2.2
  subst m
  exact h

/-- Choose an optional forbidden class separately for each full prime/order
row. Distinct primes with the same order keep distinct indices. Values at
rows outside the certified table are immaterial.

This statement identifies the obstruction predicates; it does not assert
that simultaneous survivors exist. -/
theorem exists_forbidden_family {α : ℕ} (hα : α = 1 ∨ α = 4)
    (n β d : ℕ) :
    ∃ f : (r : ℕ × ℕ) → Option (Fin r.2),
      ∀ r ∈ SunPrimeOrderData062e.rows, ∀ b : ℕ,
        Bad r.1 α n β d b ↔
          ∃ c : Fin r.2, f r = some c ∧ b % r.2 = c.val := by
  classical
  have hlocal : ∀ r : ℕ × ℕ, ∃ o : Option (Fin r.2),
      ∀ _hr : r ∈ SunPrimeOrderData062e.rows, ∀ b : ℕ,
        Bad r.1 α n β d b ↔
          ∃ c : Fin r.2, o = some c ∧ b % r.2 = c.val := by
    rintro ⟨p, m⟩
    by_cases hr : (p, m) ∈ SunPrimeOrderData062e.rows
    · rcases row_bad_empty_or_unique_residue hr hα n β d with hnone | hclass
      · refine ⟨none, ?_⟩
        intro _ b
        constructor
        · intro hb
          exact (hnone b hb).elim
        · rintro ⟨c, hc, _⟩
          cases hc
      · obtain ⟨c, hc, _⟩ := hclass
        refine ⟨some c, ?_⟩
        intro _ b
        constructor
        · intro hb
          exact ⟨c, rfl, (hc b).mp hb⟩
        · rintro ⟨c', he, heq⟩
          have hcc : c = c' := Option.some.inj he
          subst c'
          exact (hc b).mpr heq
    · refine ⟨none, ?_⟩
      intro hr'
      exact (hr hr').elim
  refine ⟨fun r => Classical.choose (hlocal r), ?_⟩
  intro r hr b
  exact Classical.choose_spec (hlocal r) hr b

/-- Convert the optional row family into one natural forbidden value per prime,
indexed through its actual order. If a row has no bad exponent, assigning zero
may exclude an extra harmless class. Consequently this theorem asserts only
that every bad exponent lies in the assigned class. -/
theorem exists_total_forbidden_family {α : ℕ} (hα : α = 1 ∨ α = 4)
    (n β d : ℕ) :
    ∃ forbidden : ℕ → ℕ,
      ∀ r ∈ SunPrimeOrderData062e.rows, ∀ b : ℕ,
        Bad r.1 α n β d b →
          b % r.2 = forbidden r.1 % r.2 := by
  obtain ⟨f, hf⟩ := exists_forbidden_family hα n β d
  let forbidden : ℕ → ℕ := fun p =>
    match f (p, orderOf (9 : ZMod p)) with
    | none => 0
    | some c => c.val
  refine ⟨forbidden, ?_⟩
  rintro ⟨p, m⟩ hr b hb
  have horder : orderOf (9 : ZMod p) = m :=
    (SunPrimeOrderData062e.rows_sound (p, m) hr).2.2.2.2
  subst m
  obtain ⟨c, hc, hbmod⟩ := (hf (p, orderOf (9 : ZMod p)) hr b).mp hb
  have hvalue : forbidden p = c.val := by
    dsimp only [forbidden]
    rw [hc]
  calc
    b % orderOf (9 : ZMod p) = c.val := hbmod
    _ = forbidden p % orderOf (9 : ZMod p) := by
      rw [hvalue, Nat.mod_eq_of_lt c.isLt]

/-- The total prime-indexed function required by the existing core-axis API:
avoiding its assigned class guarantees avoidance of the original equation.
No converse, survivor count, or simultaneous-existence claim is asserted. -/
theorem exists_total_safe_family {α : ℕ} (hα : α = 1 ∨ α = 4)
    (n β d : ℕ) :
    ∃ forbidden : ℕ → ℕ,
      ∀ r ∈ SunPrimeOrderData062e.rows, ∀ b : ℕ,
        b % r.2 ≠ forbidden r.1 % r.2 →
          ¬ Bad r.1 α n β d b := by
  obtain ⟨forbidden, hforbidden⟩ := exists_total_forbidden_family hα n β d
  refine ⟨forbidden, ?_⟩
  intro r hr b hsafe hbad
  exact hsafe (hforbidden r hr b hbad)

end SunPrimeOrderBridge062e

#print axioms SunPrimeOrderBridge062e.row_not_dvd_nine
#print axioms SunPrimeOrderBridge062e.row_not_dvd_coefficient
#print axioms SunPrimeOrderBridge062e.row_order_positive
#print axioms SunPrimeOrderBridge062e.row_bad_empty_or_unique_residue
#print axioms SunPrimeOrderBridge062e.exists_forbidden_family
#print axioms SunPrimeOrderBridge062e.exists_total_forbidden_family
#print axioms SunPrimeOrderBridge062e.exists_total_safe_family
