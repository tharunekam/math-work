import Mathlib

/-! Width-twenty witnesses for ambiguous masked outputs beside a gap-eight
wall. The east input is arbitrary at each tick, as in the strip relaxation.
The low bit of the strip encodes physical site one. -/

namespace W51.GapEight

def step (r : Nat) (wall outside : Bool) : Nat :=
  let left := 2 * r + wall.toNat
  let right := r / 2 + 524288 * outside.toNat
  (left ^^^ (r ||| right)) % 1048576

def run (wall period outside initial : Nat) : Nat → Nat
  | 0 => initial
  | t + 1 => step (run wall period outside initial t)
      (wall.testBit (t % period)) (outside.testBit t)

def TwoLoops (wall period initial len offset x y : Nat) : Prop :=
  0 < period ∧ len % period = 0 ∧ offset < len ∧
    wall.testBit (offset % period) = false ∧
    run wall period x initial len = initial ∧
    run wall period y initial len = initial ∧
    (run wall period x initial offset).testBit 0 = false ∧
    (run wall period y initial offset).testBit 0 = true

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The 13-tick wall begins 11011 and ends with eight white ticks. -/
theorem B_loops :
    TwoLoops 0x1b 13 932949 91 54
      0x400100204201098126000 0x34800004025080222800000 := by
  unfold TwoLoops
  decide

/-- Repeat two cores, 10011 then 11011, each followed by eight white
ticks. The two walks return to the same 20-bit strip and same wall phase. -/
theorem AB_loops :
    TwoLoops 0x36019 26 760941 130 80
      0x10c010423402018084000002001428800 0x10404d14042010180000004880028800 := by
  unfold TwoLoops
  decide

#print axioms B_loops
#print axioms AB_loops

end W51.GapEight
