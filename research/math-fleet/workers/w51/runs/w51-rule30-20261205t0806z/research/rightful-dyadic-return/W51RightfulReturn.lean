module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import W51ThreeLaneAction

@[expose] public section
namespace W51.RightfulReturn

open Ruliology.CellularAutomata.Rule30Diagonals (xor_accum_periodic)
open W51.ThreeLane (pair triple triple_update triple_injective period_four)

/-- Rowland's reflected, edge-normalized coordinates. Coordinate zero is the
first black site. Every interior site of the initial row is arbitrary, including
an infinite suffix. Time is the first index of this recursive definition. -/
def evolve (q : Nat → Bool) : Nat → Nat → Bool
  | 0, 0 => true
  | 0, j+1 => q j
  | _+1, 0 => true
  | t+1, 1 => !(evolve q t 1)
  | t+1, j+2 => xor (evolve q t (j+2)) (evolve q t (j+1) || evolve q t j)

def R (q : Nat → Bool) (j t : Nat) := evolve q t j

private theorem R_zero (q : Nat → Bool) (t : Nat) : R q 0 t=true := by
  cases t <;> rfl

private theorem R_step (q : Nat → Bool) (j t : Nat) :
    R q (j+2) (t+1)=xor (R q (j+2) t) (R q (j+1) t || R q j t) := rfl

private theorem first_period (q : Nat → Bool) (t : Nat) : R q 1 (t+2)=R q 1 t := by
  change !(!(R q 1 t))=R q 1 t
  cases R q 1 t <;> rfl

private theorem three (q : Nat → Bool) (j p : Nat) (even : p%2=0)
    (a : ∀ t, R q j (t+p)=R q j t) (b : ∀ t, R q (j+1) (t+p)=R q (j+1) t) (t : Nat) :
    R q (j+2) (t+4*p)=R q (j+2) t ∧ R q (j+3) (t+4*p)=R q (j+3) t ∧
      R q (j+4) (t+4*p)=R q (j+4) t := by
  let input (s : Nat) := pair (R q j s) (R q (j+1) s)
  let state (s : Nat) := triple (R q (j+2) s) (R q (j+3) s) (R q (j+4) s)
  have clock (s : Nat) : input (s+p)=input s := by
    dsimp only [input]
    rw [a,b]
  have step (s : Nat) : state (s+1)=W51.ThreeLane.update (input s) (state s) := by
    dsimp only [state,input]
    rw [triple_update,R_step q j s,R_step q (j+1) s,R_step q (j+2) s]
  exact triple_injective _ _ _ _ _ _ (period_four input state p even clock step t)

private theorem second (q : Nat → Bool) (t : Nat) : R q 2 (t+2)=R q 2 t := by
  have flip (s : Nat) : R q 2 (s+1) = !(R q 2 s) := by
    rw [R_step q 0 s,R_zero q,Bool.or_true]
    cases R q 2 s <;> rfl
  rw [show t+2=t+1+1 by omega,flip,flip]
  cases R q 2 t <;> rfl

theorem adjacent (q : Nat → Bool) (k : Nat) : ∀ t,
    R q (3*k+1) (t+2*4^k)=R q (3*k+1) t ∧ R q (3*k+2) (t+2*4^k)=R q (3*k+2) t := by
  induction k with
  | zero => exact fun t => ⟨first_period q t,second q t⟩
  | succ k ih =>
    intro t
    have next := three q (3*k+1) (2*4^k) (by omega)
      (fun s => (ih s).1) (fun s => (ih s).2) t
    have p : 2*4^(k+1)=4*(2*4^k) := by rw [Nat.pow_succ]; ac_rfl
    rw [p,show 3*(k+1)+1=3*k+1+3 by omega,
      show 3*(k+1)+2=3*k+1+4 by omega]
    exact next.2

theorem multiple (q : Nat → Bool) (k : Nat) : ∀ t, R q (3*k) (t+4^k)=R q (3*k) t := by
  cases k with
  | zero => intro t; exact (R_zero q _).trans (R_zero q _).symm
  | succ k =>
    have h := xor_accum_periodic (x:=R q (3*k+3)) (L:=2*4^k)
      (g:=fun t => R q (3*k+2) t || R q (3*k+1) t) (R_step q (3*k+1))
      (fun t => by rw [(adjacent q k t).1,(adjacent q k t).2])
    intro t
    have p : 4^(k+1)=2*(2*4^k) := by rw [Nat.pow_succ]; omega
    rw [p,show 3*(k+1)=3*k+3 by omega]
    exact h t

def period (j : Nat) := if j%3=0 then 4^(j/3) else 2*4^(j/3)

/-- Every normalized white-tail row repeats on each right-moving diagonal from
time zero. The clocks on triples of consecutive diagonals are
`4^k, 2*4^k, 2*4^k`. -/
theorem diagonal (q : Nat → Bool) (j t : Nat) : R q j (t+period j)=R q j t := by
  have divide := Nat.div_add_mod j 3
  rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with r | r | r
  · have j0 : j=3*(j/3) := by omega
    simpa only [period,if_pos r,←j0] using multiple q (j/3) t
  · have j1 : j=3*(j/3)+1 := by omega
    simpa only [period,if_neg (by omega : ¬j%3=0),←j1] using (adjacent q (j/3) t).1
  · have j2 : j=3*(j/3)+2 := by omega
    simpa only [period,if_neg (by omega : ¬j%3=0),←j2] using (adjacent q (j/3) t).2

private theorem repeat_clock (f : Nat → Bool) (L : Nat) (clock : ∀ t, f (t+L)=f t)
    (m t : Nat) : f (t+m*L)=f t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,clock,ih]

def exponent (j : Nat) := if j%3=0 then 2*(j/3) else 2*(j/3)+1

theorem period_power (j : Nat) : period j=2^(exponent j) := by
  have h : (4 : Nat)^(j/3)=2^(2*(j/3)) := by
    calc
      (4 : Nat)^(j/3)=(2^2)^(j/3) := rfl
      _=2^(2*(j/3)) := (Nat.pow_mul 2 2 (j/3)).symm
  by_cases z : j%3=0
  · simp only [period,exponent,if_pos z,h]
  · simp only [period,exponent,if_neg z,h,Nat.pow_succ,Nat.mul_comm 2]

/-- At every time, at least 1+ceil(3n/2) edge cells agree with the row a
further 2^n ticks later. Taking t=0 gives Rowland's dyadic return depth
lower bound for every normalized white-tail row. -/
theorem dyadic_agreement (q : Nat → Bool) (n t j : Nat) (inside : j<1+(3*n+1)/2) :
    R q j (t+2^n)=R q j t := by
  have div := Nat.div_add_mod j 3
  have lim : exponent j≤n := by
    unfold exponent
    split <;> omega
  have divides : period j ∣ 2^n := by rw [period_power]; exact Nat.pow_dvd_pow 2 lim
  obtain ⟨m,hm⟩ := divides
  rw [hm,Nat.mul_comm (period j) m]
  exact repeat_clock (R q j) (period j) (diagonal q j) m t

theorem initial_return (q : Nat → Bool) (n j : Nat) (inside : j<1+(3*n+1)/2) :
    R q j (2^n)=R q j 0 := by
  simpa only [Nat.zero_add] using dyadic_agreement q n 0 j inside

#print axioms adjacent
#print axioms multiple
#print axioms diagonal
#print axioms period_power
#print axioms dyadic_agreement
#print axioms initial_return
end W51.RightfulReturn
