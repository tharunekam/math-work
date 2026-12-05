import FormalConjectures.Other.Rule30
import Mathlib

/-! Six eastern cells driven by the center bit and an arbitrary seventh
eastern bit. The finite-strip method is due to the Rule 30 Prize Kit. -/

namespace W51.MixedClock

structure Window where
  one : Bool
  two : Bool
  three : Bool
  four : Bool
  five : Bool
  six : Bool
  deriving DecidableEq, Fintype

def take (t : ℕ) : Window :=
  ⟨Rule30.state t 1, Rule30.state t 2, Rule30.state t 3,
   Rule30.state t 4, Rule30.state t 5, Rule30.state t 6⟩

def step (wall external : Bool) (v : Window) : Window :=
  ⟨xor wall (v.one || v.two), xor v.one (v.two || v.three),
   xor v.two (v.three || v.four), xor v.three (v.four || v.five),
   xor v.four (v.five || v.six), xor v.five (v.six || external)⟩

theorem take_succ (t : ℕ) :
    take (t+1) = step (Rule30.centerColumn t) (Rule30.state t 7) (take t) := by
  rfl

inductive Stage | fresh | once | stable deriving DecidableEq, Fintype

def advance : Stage → Stage
  | .fresh => .once
  | .once => .stable
  | .stable => .stable

/-- Both 14-tick blocks begin and end their five-cell motif with black.
The second bit distinguishes 10011 from 11011. Nine white ticks follow. -/
def symbol (m : Bool) (j : ℕ) : Bool :=
  match j with
  | 0 | 3 | 4 => true
  | 1 => m
  | _ => false

def Window.index (v : Window) : ℕ :=
  v.one.toNat + 2*v.two.toNat + 4*v.three.toNat +
  8*v.four.toNat + 16*v.five.toNat + 32*v.six.toNat

end W51.MixedClock
