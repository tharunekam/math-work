import RamseyPascalDeficit
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Erdos77PascalDeficit

open Finset SimpleGraph

private theorem row_step (n j : ℕ) : (n+1).choose j≤2*n.choose (n/2) := by
  cases j with
  | zero =>
    rw [Nat.choose_zero_right]
    have positive := Nat.choose_pos (show n/2≤n from Nat.div_le_self _ _)
    omega
  | succ j =>
    rw [Nat.choose_succ_succ']
    have a := Nat.choose_le_middle j n
    have b := Nat.choose_le_middle (j+1) n
    omega

private theorem central_step (n : ℕ) : (2*(n+1)).choose (n+1)≤4*(2*n).choose n := by
  have a := row_step (2*n+1) (n+1)
  have b := row_step (2*n) n
  rw [show (2*n+1)/2=n by omega] at a
  rw [show (2*n)/2=n by omega] at b
  rw [show 2*(n+1)=2*n+1+1 by omega]
  omega

/-- The registered 18 seed saves at least one thirty-second of the
ordinary diagonal Pascal bound at every index at least four. -/
theorem thirty_one (seed : classicalRamsey 4 4=18) (k : ℕ) (hk : 4≤k) :
    32*diagonalRamsey k ≤ 31*(2*k-2).choose (k-1) := by
  let n := k-4
  have cap := propagate 2 (by omega) n n
  have a := central_step n
  have b := central_step (n+1)
  have c := central_step (n+2)
  change 32*classicalRamsey k k≤_
  rw [show 2*k-2=2*(n+3) by dsimp [n]; omega,show k-1=n+3 by dsimp [n]; omega]
  rw [show 4+n=k by dsimp [n]; omega,show n+n=2*n by omega,
    show 6+n+n=2*(n+3) by omega,show 3+n=n+3 by omega] at cap
  omega

/-- The two central Vandermonde factors already absorb the rounding loss. -/
theorem label_rounding_room (t : ℕ) (ht : 7≤t) :
    1056*(2*t-1).choose t ≤ (4*t).choose (2*t) := by
  have small : 1056≤(14:ℕ).choose 7 := by decide
  have a := Nat.choose_le_choose 7 (show 14≤2*t by omega)
  have b := Nat.choose_le_middle 7 (2*t)
  rw [show 2*t/2=t by omega] at b
  have c := Nat.choose_le_choose t (show 2*t-1≤2*t by omega)
  have product := Nat.mul_le_mul (small.trans (a.trans b)) c
  have term := Finset.single_le_sum (f := fun i : ℕ => ((2*t).choose i)^2)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show t<2*t+1 by omega))
  rw [Nat.sum_range_choose_sq,show 2*(2*t)=4*t by omega] at term
  rw [← Nat.pow_two] at product
  exact product.trans term

/-- The seeded diagonal Ramsey bound fits all slots after integer rounding,
including the exceptional first index 31. -/
theorem odd_budget (seed : classicalRamsey 4 4=18) (t : ℕ) (ht : 15≤t) :
    diagonalRamsey (2*t+1)-1 ≤
      ((2*t+1)+(2*t-1)).choose (2*t-1) - (2*t-1).choose t := by
  by_cases first : t=15
  · subst t
    have cap := propagate 2 (by omega) 27 27
    change classicalRamsey 31 31-1 ≤ (60:ℕ).choose 29 - (29:ℕ).choose 15
    change classicalRamsey 31 31+2*(54:ℕ).choose 27 ≤ (60:ℕ).choose 30 at cap
    have c54_27 : (54:ℕ).choose 27=1946939425648112 := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide : 27≤54)]
      decide
    have c60_30 : (60:ℕ).choose 30=118264581564861424 := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide : 30≤60)]
      decide
    have c60_29 : (60:ℕ).choose 29=114449595062769120 := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide : 29≤60)]
      decide
    have c29_15 : (29:ℕ).choose 15=77558760 := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide : 15≤29)]
      decide
    rw [c54_27,c60_30] at cap
    rw [c60_29,c29_15]
    omega
  · let k := 2*t+1
    let U := (4*t).choose (2*t)
    let B := (4*t).choose (2*t-1)
    let A := (2*t-1).choose t
    have degree := thirty_one seed k (by dsimp [k]; omega)
    rw [show 2*k-2=4*t by dsimp [k]; omega,show k-1=2*t by dsimp [k]; omega] at degree
    change 32*diagonalRamsey k≤31*U at degree
    have rounding : 1056*A≤U := label_rounding_room t (by omega)
    have shift := Nat.choose_succ_right_eq (4*t) (2*t-1)
    rw [show 2*t-1+1=2*t by omega,show 4*t-(2*t-1)=k by dsimp [k]; omega] at shift
    change U*(2*t)=B*k at shift
    have pos : 0<k := by dsimp [k]; omega
    have hk : 33≤k := by dsimp [k]; omega
    have middle : 32*U≤33*B := by
      by_contra! bad
      have step := Nat.mul_lt_mul_of_pos_right bad pos
      have extra := Nat.mul_le_mul_right U hk
      have id : k=2*t+1 := rfl
      nlinarith only [step,extra,shift,id,congrArg (fun n : ℕ => U*n) id]
    change diagonalRamsey k-1≤((2*t+1)+(2*t-1)).choose (2*t-1)-A
    rw [show (2*t+1)+(2*t-1)=4*t by omega]
    change diagonalRamsey k-1≤B-A
    omega

end Erdos77PascalDeficit

#print axioms Erdos77PascalDeficit.thirty_one
#print axioms Erdos77PascalDeficit.label_rounding_room
#print axioms Erdos77PascalDeficit.odd_budget
