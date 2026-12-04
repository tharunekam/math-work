import W21Rule30.FrontCertificateBound

/-!
# Canonical finite-seed support and the front-certificate age bound

The support argument is the standard light-cone induction. The optional-lag
probe matches the mathematical device in sponsor PR 533. This module binds the
arithmetic method limitation to actual canonical Rule 30 states; it does not
assert any upper bound on the number of words in the actual orbit.
-/

namespace MathFleetW21Rule30

theorem state_eq_false_of_lt_neg_time (t : ℕ) (i : ℤ)
    (h : i < -(t : ℤ)) : Rule30.state t i = false := by
  induction t generalizing i with
  | zero =>
      have hi : i ≠ 0 := by omega
      simp [Rule30.state_zero, hi]
  | succ t ih =>
      have hl := ih (i - 1) (by omega)
      have hc := ih i (by omega)
      have hr := ih (i + 1) (by omega)
      change xor (Rule30.state t (i - 1))
        (Rule30.state t i || Rule30.state t (i + 1)) = false
      rw [hl, hc, hr] <;> rfl

def lagRadius (lag : Option ℕ) : ℕ := lag.getD 0

def lagProbe (lag : Option ℕ) (t : ℕ) (i : ℤ) : Bool :=
  match lag with
  | none => Rule30.state t i
  | some p => xor (Rule30.state t i) (Rule30.state (t + p) i)

theorem lagProbe_left_support {lag : Option ℕ} {t : ℕ} {i : ℤ}
    (hit : lagProbe lag t i = true) : -((t + lagRadius lag : ℕ) : ℤ) ≤ i := by
  by_contra h
  have hi : i < -((t + lagRadius lag : ℕ) : ℤ) := by omega
  cases lag with
  | none =>
      have hz := state_eq_false_of_lt_neg_time t i (by simpa [lagRadius] using hi)
      simp [lagProbe, hz] at hit
  | some p =>
      have hi' : i < -((t + p : ℕ) : ℤ) := by simpa [lagRadius] using hi
      have hz := state_eq_false_of_lt_neg_time t i (by omega)
      have hz' := state_eq_false_of_lt_neg_time (t + p) i hi'
      simp [lagProbe, hz, hz'] at hit

/--
Every actual-seed marked probe satisfying the existing visibility and margin
conditions has certified age at most `2*w - 4*lagRadius lag`.
-/
theorem actual_front_certificate_age_bound {lag : Option ℕ}
    (t h w : ℕ) (q : ℤ)
    (hit : lagProbe lag t q = true)
    (visibility : -(w : ℤ) + (lagRadius lag : ℤ) ≤ q + (h : ℤ))
    (margin : q + (h : ℤ) +
      2 * ((t : ℤ) + (lagRadius lag : ℤ) + (q + (h : ℤ))) ≤
        -(lagRadius lag : ℤ)) :
    t + h + 4 * lagRadius lag ≤ 2 * w := by
  have support : -((t : ℤ) + (lagRadius lag : ℤ)) ≤ q := by
    simpa only [Nat.cast_add] using lagProbe_left_support hit
  have bound := front_certificate_age_bound_int
    (t : ℤ) (h : ℤ) (w : ℤ) (lagRadius lag : ℤ) q support visibility margin
  exact_mod_cast bound

end MathFleetW21Rule30
