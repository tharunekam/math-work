import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# Exact integer allowance from a local horizon bound

Session sess-20261210-0111-c022. This arithmetic step in the finite
endpoint argument uses the quadratic form arising from cca8's assigned
original-gap estimates and c022's diagonal bound. The endpoint framework
is due to W96, 3727, 6b31, e7c4 and polarized-9c42.

The input is a bound on a local proxy sum X over at most s+1 horizons.
The arithmetic also applies when the scale D vanishes.
-/

namespace LocalHorizonAllowanceC022

/-- The integer part of the nonnegative quadratic root. -/
def allowance (D U s : ℕ) : ℕ :=
  (D + Nat.sqrt (D^2 + 32*D^2*U*(s+1))) / 2

private theorem complete_square {X D : ℕ} (h : D ≤ 2*X) :
    (2*X-D)^2 + 4*(D*X) = 4*X^2 + D^2 := by
  let y := 2*X-D
  have e : y+D = 2*X := Nat.sub_add_cancel h
  change y^2 + 4*(D*X) = _
  calc
    _ = y^2 + 2*D*(2*X) := by ring
    _ = (y+D)^2 + D^2 := by rw [← e]; ring
    _ = _ := by rw [e]; ring

/-- The allowance is exact. Every integer up to it satisfies the original
quadratic inequality, including the allowance itself. -/
theorem allowance_iff {X D U s : ℕ} :
    X ≤ allowance D U s ↔ X^2 ≤ D*X + 8*D^2*U*(s+1) := by
  unfold allowance
  rw [show X ≤ (D + Nat.sqrt (D^2 + 32*D^2*U*(s+1))) / 2 ↔
    2*X-D ≤ Nat.sqrt (D^2 + 32*D^2*U*(s+1)) by omega, Nat.le_sqrt']
  by_cases h : D ≤ 2*X
  · have hs := complete_square h
    have he : 32*D^2*U*(s+1) = 4*(8*D^2*U*(s+1)) := by ring
    omega
  · have hx : X ≤ D := by omega
    have hd : X^2 ≤ D*X := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right X hx
    rw [Nat.sub_eq_zero_of_le (by omega : 2*X ≤ D), Nat.zero_pow (by decide : 0 < 2)]
    omega

/-- Sharp upper bound for a proxy sum satisfying the local second moment
estimate. -/
theorem sharp {X D U s : ℕ} (h : X^2 ≤ D*X + 8*D^2*U*(s+1)) :
    X ≤ allowance D U s :=
  allowance_iff.mpr h

/-- A simpler allowance with the scale outside the integer square root. -/
theorem allowance_le_simple (D U s : ℕ) :
    allowance D U s ≤ D*(2 + Nat.sqrt (8*U*(s+1))) := by
  let t := Nat.sqrt (8*U*(s+1))
  have ht : 8*U*(s+1) ≤ (t+1)^2 := (Nat.lt_succ_sqrt' _).le
  have hs : D^2 + 32*D^2*U*(s+1) ≤ (D*(3+2*t))^2 := by
    calc
      _ = D^2 + 4*D^2*(8*U*(s+1)) := by ring
      _ ≤ D^2 + 4*D^2*(t+1)^2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
      _ ≤ D^2 + 4*D^2*(t+1)^2 + 4*D^2*(t+1) := Nat.le_add_right _ _
      _ = _ := by ring
  have hr := Nat.sqrt_le_sqrt hs
  rw [Nat.sqrt_eq'] at hr
  have e : D + D*(3+2*t) = 2*(D*(2+t)) := by ring
  unfold allowance
  change _ ≤ D*(2+t)
  omega

theorem simple {X D U s : ℕ} (h : X^2 ≤ D*X + 8*D^2*U*(s+1)) :
    X ≤ D*(2 + Nat.sqrt (8*U*(s+1))) :=
  (sharp h).trans (allowance_le_simple D U s)

/-- Rounding the square root down before multiplying by D can cost more
than the slack in the proposed coefficient 1 + floor(sqrt(8U(s+1))). -/
theorem one_extra_fails :
    (10:ℕ)^2 ≤ 3*10 + 8*3^2*1*(0+1) ∧ 3*(1 + Nat.sqrt (8*1*(0+1))) < 10 := by
  have h : Nat.sqrt (8*1*(0+1)) < 3 := Nat.sqrt_lt'.mpr (by decide)
  exact ⟨by decide, by omega⟩

end LocalHorizonAllowanceC022

#print axioms LocalHorizonAllowanceC022.allowance_iff
#print axioms LocalHorizonAllowanceC022.sharp
#print axioms LocalHorizonAllowanceC022.allowance_le_simple
#print axioms LocalHorizonAllowanceC022.simple
#print axioms LocalHorizonAllowanceC022.one_extra_fails
