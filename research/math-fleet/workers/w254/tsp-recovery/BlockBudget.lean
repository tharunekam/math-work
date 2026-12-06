prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace W254

/-- The maximal cost of a row, including the exit test on its last column. -/
def rowCost (m : Nat) := 7+33*m

/-- The active-list round, from PC 39 back to PC 39. -/
def roundCost (m : Nat) := 32+m*rowCost m

/-- Costs for setup, the two-dimensional bound scan, at most n adaptive rounds, and output. -/
def programBound (n : Nat) :=
  (25+6*n+n*(5+6*n)) + n*roundCost n + (104+6*n)

theorem rowCost_mono {m n : Nat} (h : m≤n) : rowCost m≤rowCost n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 33 h) 7

theorem roundCost_mono {m n : Nat} (h : m≤n) : roundCost m≤roundCost n :=
  Nat.add_le_add_left (Nat.mul_le_mul h (rowCost_mono h)) 32

theorem size_le_cap (n : Nat) : n≤(n+1)^7 := by
  have once : (n+1)^1 ≤ (n+1)^7 := Nat.pow_le_pow_right (by omega) (by decide)
  simpa only [Nat.pow_one] using Nat.le_trans (show n≤(n+1)^1 by simp) once

/-- A single exponent handles both the instruction fuel and all oracle input sizes. -/
theorem programBound_le_cap (n : Nat) (large : 3≤n) : programBound n≤(n+1)^7 := by
  let a := n+1
  have pos : 0<a := by simp [a]
  have one : 1≤a^3 := Nat.one_le_pow _ _ pos
  have small : n≤a := by simp [a]
  have ni : n≤a^3 := Nat.le_trans small (by simpa using
      (Nat.pow_le_pow_right pos (show 1≤3 by decide)))
  have sq : n*n≤a^3 := Nat.le_trans (Nat.mul_le_mul small small) (by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      (Nat.pow_le_pow_right pos (show 2≤3 by decide)))
  have cu : (n*n)*n≤a^3 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      (Nat.mul_le_mul (Nat.mul_le_mul small small) small)
  have expanded : programBound n = 129+49*n+13*(n*n)+33*((n*n)*n) := by
    simp only [programBound,roundCost,rowCost,Nat.mul_add]
    rw [Nat.mul_comm n 5,Nat.mul_comm n 32,Nat.mul_comm n 7,
      Nat.mul_left_comm n 6 n,Nat.mul_left_comm n 7 n,Nat.mul_left_comm n 33 n,
      Nat.mul_left_comm n 33 (n*n),←Nat.mul_assoc n n n]
    omega
  have bound : programBound n≤224*a^3 := by
    rw [expanded]
    omega
  have scale : 224≤a^4 := Nat.le_trans (show 224≤4^4 by decide)
      (Nat.pow_le_pow_left (show 4≤a by omega) 4)
  calc
    programBound n≤224*a^3 := bound
    _ ≤ a^4*a^3 := Nat.mul_le_mul_right _ scale
    _ = a^7 := (Nat.pow_add a 4 3).symm

#print axioms programBound_le_cap
#print axioms size_le_cap
end W254
