prelude
import FleetHelpers.SignedPolynomials

namespace FleetHelpers.SignedSeries
open FleetHelpers.SignedPolynomials

/-! The rounded three-deletion recurrence above order twelve. Polynomials use
ascending powers. The index n is 12+18t+r. -/

def budget : Nat → Poly
  | 0 => [124, 606, 990, 540]
  | 1 => [161, 721, 1080, 540]
  | 2 => [204, 846, 1170, 540]
  | 3 => [255, 981, 1260, 540]
  | 4 => [313, 1126, 1350, 540]
  | 5 => [380, 1281, 1440, 540]
  | 6 => [456, 1446, 1530, 540]
  | 7 => [541, 1621, 1620, 540]
  | 8 => [636, 1806, 1710, 540]
  | 9 => [742, 2001, 1800, 540]
  | 10 => [859, 2206, 1890, 540]
  | 11 => [987, 2421, 1980, 540]
  | 12 => [1128, 2646, 2070, 540]
  | 13 => [1281, 2881, 2160, 540]
  | 14 => [1448, 3126, 2250, 540]
  | 15 => [1629, 3381, 2340, 540]
  | 16 => [1824, 3646, 2430, 540]
  | 17 => [2034, 3921, 2520, 540]
  | 18 => [2260, 4206, 2610, 540]
  | _ => []

def remainder : Nat → Poly
  | 0 => [2, 2]
  | 1 => [10, 14]
  | 2 => [0, 0]
  | 3 => [11, 14]
  | 4 => [1, 2]
  | 5 => [0, 0]
  | 6 => [8, 8]
  | 7 => [8, 8]
  | 8 => [0, 0]
  | 9 => [3, 2]
  | 10 => [17, 14]
  | 11 => [0, 0]
  | 12 => [18, 14]
  | 13 => [2, 2]
  | 14 => [0, 0]
  | 15 => [12, 8]
  | 16 => [12, 8]
  | 17 => [0, 0]
  | _ => []

def gap : Nat → Poly
  | 0 => [7, 16]
  | 1 => [0, 4]
  | 2 => [11, 18]
  | 3 => [1, 4]
  | 4 => [12, 16]
  | 5 => [14, 18]
  | 6 => [7, 10]
  | 7 => [8, 10]
  | 8 => [17, 18]
  | 9 => [15, 16]
  | 10 => [2, 4]
  | 11 => [20, 18]
  | 12 => [3, 4]
  | 13 => [20, 16]
  | 14 => [23, 18]
  | 15 => [12, 10]
  | 16 => [13, 10]
  | 17 => [26, 18]
  | _ => []

def correction : Nat → Nat
  | 0 => 10
  | 1 => 0
  | 2 => 26
  | 3 => 10
  | 4 => 36
  | 5 => 26
  | 6 => 10
  | 7 => 18
  | 8 => 26
  | 9 => 10
  | 10 => 0
  | 11 => 26
  | 12 => 10
  | 13 => 36
  | 14 => 26
  | 15 => 10
  | 16 => 18
  | 17 => 26
  | _ => 0

private theorem table_check (r : Nat) (hr : r < 18) :
    times [13+r,18] (budget r) = plus (times [10+r,18] (budget (r+1))) (remainder r) ∧
    plus (remainder r) (plus [1] (gap r)) = [10+r,18] ∧
    plus (scale 54 (budget r)) [correction r] =
      plus (scale 5 (times [12+r,18] (times [11+r,18] [10+r,18])))
        (plus (scale 8 [12+r,18]) [10]) := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> decide +kernel

theorem step (t r : Nat) (hr : r < 18) :
    (13+18*t+r) * ev t (budget r) = (10+18*t+r) * ev t (budget (r+1)) + ev t (remainder r) ∧
    ev t (remainder r) < 10+18*t+r := by
  obtain ⟨a,b,_⟩ := table_check r hr
  have A := congrArg (ev t) a
  have B := congrArg (ev t) b
  simp only [ev_plus, ev_times, ev, Nat.mul_zero, Nat.add_zero] at A B
  have key (u : Nat) : u+r+t*18 = u+18*t+r := by omega
  rw [key, key] at A
  constructor
  · exact A
  · omega

theorem boundary (t : Nat) : ev t (budget 18) = ev (t+1) (budget 0) := by
  have cert : budget 18 = shift (budget 0) := by decide +kernel
  rw [cert, ev_shift]

/-- The exact cubic budget, with a periodic correction between zero and 36. -/
theorem cubic (t r : Nat) (hr : r < 18) :
    54 * ev t (budget r) + correction r =
      5 * ((12+18*t+r) * ((11+18*t+r)*(10+18*t+r))) + 8*(12+18*t+r)+10 := by
  have A := congrArg (ev t) (table_check r hr).2.2
  simp only [ev_plus, ev_times, ev_scale, ev, Nat.mul_zero, Nat.add_zero] at A
  have key (u : Nat) : u+r+t*18 = u+18*t+r := by omega
  rw [key, key, key] at A
  omega

theorem ceiling (u : Nat → Nat) (initial : u 12 ≤ 124)
    (advance : ∀ n : Nat, 12 ≤ n → (n-2) * u (n+1) ≤ (n+1)*u n)
    (t r : Nat) (hr : r < 18) : u (12+18*t+r) ≤ ev t (budget r) := by
  have block (k : Nat) (base : u (12+18*k) ≤ ev k (budget 0)) :
      ∀ j : Nat, j ≤ 18 → u (12+18*k+j) ≤ ev k (budget j) := by
    intro j
    induction j with
    | zero => intro _; exact base
    | succ j ih =>
      intro hj
      have jsmall : j < 18 := by omega
      have ⟨a,b⟩ := step k j jsmall
      have p := advance (12+18*k+j) (by omega)
      rw [show 12+18*k+j-2 = 10+18*k+j by omega,
        show 12+18*k+j+1 = 13+18*k+j by omega] at p
      have h := Nat.mul_le_mul_left (13+18*k+j) (ih (by omega))
      have q := Nat.le_trans p h
      rw [a] at q
      have e : (10+18*k+j)*u (13+18*k+j) < (10+18*k+j) * (ev k (budget (j+1)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [show 12+18*k+(j+1) = 13+18*k+j by omega]
      by_cases bad : ev k (budget (j+1)) + 1 ≤ u (13+18*k+j)
      · have opposite := Nat.mul_le_mul_left (10+18*k+j) bad
        omega
      · omega
  have blocks : ∀ k : Nat, u (12+18*k) ≤ ev k (budget 0) := by
    intro k
    induction k with
    | zero => exact initial
    | succ k ih =>
      have prev := block k ih 18 (by decide)
      rw [boundary] at prev
      rw [show 12+18*(k+1) = 12+18*k+18 by omega]
      exact prev
  exact block t (blocks t) r (by omega)

#print axioms ceiling
#print axioms cubic
end FleetHelpers.SignedSeries
