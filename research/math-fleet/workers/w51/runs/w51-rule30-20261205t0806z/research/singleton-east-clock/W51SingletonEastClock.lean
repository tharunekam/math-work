module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import W51ThreeLaneAction

@[expose] public section
namespace W51.SingletonEastClock

open Ruliology.CellularAutomata.Rule30Diagonals
  (R R_step R_zero R_periodic xor_accum_periodic)
open W51.ThreeLane (pair triple triple_update triple_injective period_four)

private theorem three (j p : Nat) (even : p%2=0)
    (a : ∀ t, R j (t+p)=R j t) (b : ∀ t, R (j+1) (t+p)=R (j+1) t) (t : Nat) :
    R (j+2) (t+4*p)=R (j+2) t ∧ R (j+3) (t+4*p)=R (j+3) t ∧
      R (j+4) (t+4*p)=R (j+4) t := by
  let input (s : Nat) := pair (R j s) (R (j+1) s)
  let state (s : Nat) := triple (R (j+2) s) (R (j+3) s) (R (j+4) s)
  have clock (s : Nat) : input (s+p)=input s := by
    dsimp only [input]
    rw [a,b]
  have step (s : Nat) : state (s+1)=W51.ThreeLane.update (input s) (state s) := by
    dsimp only [state,input]
    rw [triple_update,R_step j s,R_step (j+1) s,R_step (j+2) s]
  exact triple_injective _ _ _ _ _ _ (period_four input state p even clock step t)

private theorem second (t : Nat) : R 2 (t+2)=R 2 t := by
  have flip (s : Nat) : R 2 (s+1) = !(R 2 s) := by
    rw [R_step 0 s,R_zero,Bool.or_true]
    cases R 2 s <;> rfl
  rw [show t+2=t+1+1 by omega,flip,flip]
  cases R 2 t <;> rfl

theorem adjacent (k : Nat) : ∀ t,
    R (3*k+1) (t+2*4^k)=R (3*k+1) t ∧ R (3*k+2) (t+2*4^k)=R (3*k+2) t := by
  induction k with
  | zero => exact fun t => ⟨R_periodic 1 t,second t⟩
  | succ k ih =>
    intro t
    have next := three (3*k+1) (2*4^k) (by omega)
      (fun s => (ih s).1) (fun s => (ih s).2) t
    have p : 2*4^(k+1)=4*(2*4^k) := by rw [Nat.pow_succ]; ac_rfl
    rw [p,show 3*(k+1)+1=3*k+1+3 by omega,
      show 3*(k+1)+2=3*k+1+4 by omega]
    exact next.2

theorem multiple (k : Nat) : ∀ t, R (3*k) (t+4^k)=R (3*k) t := by
  cases k with
  | zero => intro t; exact (R_zero _).trans (R_zero _).symm
  | succ k =>
    have h := xor_accum_periodic (x:=R (3*k+3)) (L:=2*4^k)
      (g:=fun t => R (3*k+2) t || R (3*k+1) t) (R_step (3*k+1))
      (fun t => by rw [(adjacent k t).1,(adjacent k t).2])
    intro t
    have p : 4^(k+1)=2*(2*4^k) := by rw [Nat.pow_succ]; omega
    rw [p,show 3*(k+1)=3*k+3 by omega]
    exact h t

def period (j : Nat) := if j%3=0 then 4^(j/3) else 2*4^(j/3)

/-- The actual singleton cell on every right-moving diagonal repeats from
time zero. The clocks on triples of consecutive diagonals are
`4^k, 2*4^k, 2*4^k`. -/
theorem diagonal (j t : Nat) : R j (t+period j)=R j t := by
  have divide := Nat.div_add_mod j 3
  rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with r | r | r
  · have j0 : j=3*(j/3) := by omega
    simpa only [period,if_pos r,←j0] using multiple (j/3) t
  · have j1 : j=3*(j/3)+1 := by omega
    simpa only [period,if_neg (by omega : ¬j%3=0),←j1] using (adjacent (j/3) t).1
  · have j2 : j=3*(j/3)+2 := by omega
    simpa only [period,if_neg (by omega : ¬j%3=0),←j2] using (adjacent (j/3) t).2

#print axioms adjacent
#print axioms multiple
#print axioms diagonal
end W51.SingletonEastClock
