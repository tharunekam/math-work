module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeCutoffs
public import W51ThreeLaneAction

@[expose] public section
namespace W51.StripClock

open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (lanes lanes_periodic)
open Ruliology.CellularAutomata.Rule30MassCounterexamples (feed feedTable)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs
  (strip advance mask strip_bit localPin localG window local_period)
open W51.ThreeLane (pair triple triple_update triple_injective period_four)

def Periodic (q w p : Nat) : Prop := ∀ j, j<w+2 → ∀ t, lanes q (t+p) j=lanes q t j

/-- A block of three new columns costs at most two doublings of any even clock. -/
theorem three_more (q w p : Nat) (even : p%2=0) (old : Periodic q w p) :
    Periodic q (w+3) (4*p) := by
  let inputs (t : Nat) := pair (lanes q t w) (lanes q t (w+1))
  let state (t : Nat) := triple (lanes q t (w+2)) (lanes q t (w+3)) (lanes q t (w+4))
  have clock (t : Nat) : inputs (t+p)=inputs t := by
    dsimp only [inputs]
    rw [old w (by omega) t,old (w+1) (by omega) t]
  have step (t : Nat) : state (t+1)=W51.ThreeLane.update (inputs t) (state t) :=
    (triple_update (lanes q t w) (lanes q t (w+1)) (lanes q t (w+2))
      (lanes q t (w+3)) (lanes q t (w+4))).symm
  intro j hj t
  by_cases low : j<w+2
  · rw [show t+4*p=t+p+p+p+p by omega,old j low (t+p+p+p),
      old j low (t+p+p),old j low (t+p),old j low t]
  · have hit := period_four inputs state p even clock step t
    have same := triple_injective _ _ _ _ _ _ hit
    rcases (show j=w+2 ∨ j=w+3 ∨ j=w+4 by omega) with a | b | c
    · subst j; exact same.1
    · subst j; exact same.2.1
    · subst j; exact same.2.2

def period : Nat → Nat
  | 0 => 28
  | 1 => 56
  | 2 => 112
  | w+3 => 4*period w

private theorem even : ∀ w, period w%2=0
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | w+3 => by rw [period]; omega

theorem cutoff_period (q : Nat) : ∀ w, Periodic q w (period w)
  | 0 => lanes_periodic q 0
  | 1 => lanes_periodic q 1
  | 2 => lanes_periodic q 2
  | w+3 => three_more q w (period w) (even w) (cutoff_period q w)

theorem period_groups (k r : Nat) : period (3*k+r)=4^k*period r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1)+r=(3*k+r)+3 by omega,period,ih,Nat.pow_succ]
    ac_rfl

theorem period_formula (w : Nat) :
    period w=28*4^(w/3)*2^(w%3) := by
  have small (r : Nat) (hr : r<3) : period r=28*2^r := by
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with h | h | h <;> subst r <;> rfl
  calc
    period w=period (3*(w/3)+w%3) := congrArg period (Nat.div_add_mod w 3).symm
    _=4^(w/3)*period (w%3) := period_groups _ _
    _=28*4^(w/3)*2^(w%3) := by rw [small _ (Nat.mod_lt _ (by decide))]; ac_rfl

private theorem feed_bound (t : Nat) : feed t < 4 := by
  have h : ∀ j : Fin 28, feedTable[j.val]! < 4 := by decide +kernel
  exact h ⟨t%28, by omega⟩

private theorem high (q w t j : Nat) (hj : w+2≤j) : (strip q w t).testBit j=false := by
  have mz : (mask w).testBit j=false := by
    simp only [mask,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : 2≤j),Bool.true_and,decide_eq_false (by omega : ¬j-2<w)]
  have fz (b : Nat) : (feed b).testBit j=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (feed_bound b) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)))
  cases t <;> simp only [strip,advance,Nat.testBit_or,Nat.testBit_and,mz,fz,
    Bool.and_false,Bool.false_or]

theorem strip_period (q w t : Nat) : strip q w (t+period w)=strip q w t := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<w+2
  · rw [strip_bit q w _ j h,strip_bit q w t j h,cutoff_period q w j h t]
  · have hj : w+2≤j := by omega
    rw [high q w _ j hj,high q w t j hj]

/-- A spike-count shift valid simultaneously for every suffix and both local
wall tests. The time displacement is twice the improved strip period. -/
def scale (w : Nat) := 4^(w/3)*2^(w%3)

def jump (w : Nat) := 8*scale w

theorem tests_repeat (n q w : Nat) (hn : 3≤n) :
    (localPin (n+jump w) (window (n+jump w) q w)=localPin n (window n q w)) ∧
    (localG (n+jump w) (window (n+jump w) q w)=localG n (window n q w)) := by
  have form : period w=28*scale w := by rw [period_formula]; exact Nat.mul_assoc _ _ _
  have time : 7*jump w=period w+period w := by rw [form]; unfold jump; omega
  apply local_period n q w (jump w) hn (by unfold jump; omega) (by unfold jump; omega)
  rw [time,strip_period]
  simpa only [Nat.zero_add] using strip_period q w 0

#print axioms strip_period
#print axioms tests_repeat

#print axioms three_more
#print axioms cutoff_period
#print axioms period_groups
#print axioms period_formula
end W51.StripClock
