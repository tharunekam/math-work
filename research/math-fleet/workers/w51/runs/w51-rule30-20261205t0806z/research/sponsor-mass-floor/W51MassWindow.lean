module

public import Ruliology.CellularAutomata.Rule30MassCounterexamples

@[expose] public section

namespace W51.MassWindow

open Ruliology.CellularAutomata.Rule30MassCounterexamples (feed)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (lanes)

/-- Concatenate the low k bits of lo with all bits of hi. -/
def join (k lo hi : Nat) := (hi <<< k) ||| (lo % 2^k)

theorem join_low (k lo hi i : Nat) (h : i < k) :
    (join k lo hi).testBit i = lo.testBit i := by
  simp [join, Nat.testBit_shiftLeft, h, show ¬ k ≤ i by omega]

theorem join_high (k lo hi i : Nat) :
    (join k lo hi).testBit (k+i) = hi.testBit i := by
  simp [join, Nat.testBit_shiftLeft, show ¬ k+i<k by omega]

/-- Update the w active lanes. The two incoming bits come from the sponsor's
28-tick feed; each lane adds the OR of the two lanes below it modulo two. -/
def step (w t s : Nat) : Nat :=
  let p := join 2 (feed t) s
  (s ^^^ ((p >>> 1) ||| p)) % 2^w

def Good (w q t s : Nat) : Prop :=
  ∀ i, i < w → s.testBit i = lanes q t (i+2)

private theorem joined (w q t s : Nat) (h : Good w q t s) (j : Nat) (hj : j < w+2) :
    (join 2 (feed t) s).testBit j = lanes q t j := by
  by_cases small : j < 2
  · rw [join_low _ _ _ _ small]
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> cases t <;> rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j=i+2 := ⟨j-2, by omega⟩
    calc
      (join 2 (feed t) s).testBit (i+2) = s.testBit i := by
        rw [Nat.add_comm i 2, join_high]
      _ = lanes q t (i+2) := h i (by omega)

theorem step_good (w q t s : Nat) (h : Good w q t s) : Good w q (t+1) (step w t s) := by
  intro i hi
  simp only [step, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
  rw [h i hi, show 1+i=i+1 by omega, joined w q t s h (i+1) (by omega),
    joined w q t s h i (by omega)]
  rfl

def walk (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | k+1, t, s => walk w k (t+1) (step w t s)

theorem walk_good (w q k t s : Nat) (h : Good w q t s) :
    Good w q (t+k) (walk w k t s) := by
  induction k generalizing t s with
  | zero => simpa only [Nat.add_zero, walk] using h
  | succ k ih =>
    have g := ih (t+1) (step w t s) (step_good w q t s h)
    simpa only [walk, show t+(k+1)=(t+1)+k by omega] using g

theorem walk_add (w m k t s : Nat) :
    walk w (m+k) t s = walk w k (t+m) (walk w m t s) := by
  induction m generalizing t s with
  | zero => simp only [Nat.zero_add, Nat.add_zero, walk]
  | succ m ih =>
    rw [Nat.succ_add]
    change walk w (m+k) (t+1) (step w t s) =
      walk w k (t+(m+1)) (walk w m (t+1) (step w t s))
    rw [ih, show (t+1)+m=t+(m+1) by omega]

theorem walk_from_seed (w q k : Nat) : Good w q k (walk w k 0 q) := by
  have h : Good w q 0 q := by
    intro i _
    simp [lanes, show ¬ i+2<2 by omega]
  simpa only [Nat.zero_add] using walk_good w q k 0 q h

#print axioms step_good
#print axioms walk_good
#print axioms walk_add
#print axioms walk_from_seed

end W51.MassWindow
