import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace A154258.Lifting

variable {R : Type*} [CommRing R]

private abbrev f (n : ℕ) : R := (Nat.fib n : R)

private theorem rec (n : ℕ) : f (R := R) (n+2) = f n + f (n+1) := by
  unfold f
  rw [Nat.fib_add_two, Nat.cast_add]

private theorem addition (a d : ℕ) :
    f (R := R) (a + (d + 1)) = f a * f d + f (a+1) * f (d+1) := by
  simpa [f, Nat.add_assoc] using congrArg (fun n : ℕ => (n : R)) (Nat.fib_add a d)

private theorem wronskian (a d : ℕ) :
    f (R := R) a * f (a+d+1) - f (a+1) * f (a+d) = (-1 : R)^(a+1) * f d := by
  induction a with
  | zero => simp [f]
  | succ a ih =>
    rw [show a+1+d+1 = (a+d)+2 by omega, show a+1+d = a+d+1 by omega,
      rec, rec, pow_succ]
    linear_combination -ih

/-- Catalan's identity over any commutative ring for a nonnegative starting index. -/
theorem catalan (a L : ℕ) :
    (Nat.fib a : R) * (Nat.fib (a+2*L) : R) - (Nat.fib (a+L) : R)^2 =
      (-1 : R)^(a+1) * (Nat.fib L : R)^2 := by
  change f a * f (a+2*L) - (f (a+L))^2 = (-1 : R)^(a+1) * (f L)^2
  cases L with
  | zero => simp [f]; ring
  | succ d =>
    have h0 := addition (R := R) a d
    have h1 := addition (R := R) (a+(d+1)) d
    have hw := wronskian (R := R) a (d+1)
    rw [show a + 2*(d+1) = (a+(d+1))+(d+1) by omega, h1]
    linear_combination (f (a+(d+1))) * (-h0) + f (d+1) * hw

/-- Three equally spaced Fibonacci values cannot all lie in one residue class
if the prime modulus does not divide the Fibonacci number at the stride. -/
theorem three_way_escape [IsDomain R] (a L : ℕ) (bad : R)
    (h : (Nat.fib L : R) ≠ 0) :
    (Nat.fib a : R) ≠ bad ∨ (Nat.fib (a+L) : R) ≠ bad ∨
      (Nat.fib (a+2*L) : R) ≠ bad := by
  by_contra! hc
  obtain ⟨h0,h1,h2⟩ := hc
  have e := catalan (R := R) a L
  rw [h0,h1,h2, ← pow_two, sub_self] at e
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ h)) e.symm

/-- Reinsert one omitted prime into a modular avoidance problem.
`Good` can require the index parity and all earlier prime tests. -/
theorem lift_preserving [IsDomain R] (Good : ℕ → Prop) (a L : ℕ) (bad : R)
    (ha : Good a) (hperiod : ∀ j, Good j → Good (j+L))
    (hL : (Nat.fib L : R) ≠ 0) :
    ∃ j, a ≤ j ∧ j ≤ a+2*L ∧ Good j ∧ (Nat.fib j : R) ≠ bad := by
  rcases three_way_escape a L bad hL with h | h | h
  · exact ⟨a, le_rfl, by omega, ha, h⟩
  · exact ⟨a+L, by omega, by omega, hperiod a ha, h⟩
  · refine ⟨a+2*L, by omega, le_rfl, ?_, h⟩
    simpa [two_mul, Nat.add_assoc] using hperiod (a+L) (hperiod a ha)

/-- At fixed index parity a repeated Fibonacci value has at most two possible
successors. An orbit of distinct Fibonacci states therefore hits one forbidden
coordinate at most twice. -/
theorem successor_alternatives [IsDomain R] (a b : ℕ)
    (hpar : a % 2 = b % 2) (he : (Nat.fib a : R) = (Nat.fib b : R)) :
    (Nat.fib (a+1) : R) = (Nat.fib (b+1) : R) ∨
      (Nat.fib (a+1) : R) + (Nat.fib (b+1) : R) = (Nat.fib a : R) := by
  have hpow : (-1 : R)^(a+1) = (-1 : R)^(b+1) := by
    rw [neg_one_pow_eq_pow_mod_two (a+1), neg_one_pow_eq_pow_mod_two (b+1)]
    congr 1
    omega
  have hA := wronskian (R := R) a 1
  have hB := wronskian (R := R) b 1
  rw [rec] at hA hB
  change f (R := R) a = f b at he
  rw [← he, ← hpow] at hB
  have hprod : (f (R := R) (a+1) - f (b+1)) * (f (a+1) + f (b+1) - f a) = 0 := by
    linear_combination hB - hA
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end A154258.Lifting

#print axioms A154258.Lifting.catalan
#print axioms A154258.Lifting.three_way_escape
#print axioms A154258.Lifting.lift_preserving
#print axioms A154258.Lifting.successor_alternatives
