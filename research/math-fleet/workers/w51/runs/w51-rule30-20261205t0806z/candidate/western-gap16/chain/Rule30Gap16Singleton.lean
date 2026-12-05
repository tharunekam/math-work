import Rule30Gap16Chain10

namespace W51.Gap16Packed.Chain

private def checkRow (x : Nat) : Bool :=
  let y := ticks cap 16 x
  let z := ticks cap 16 y
  (x % (1 <<< 87867) == y % (1 <<< 87867)) && (x == z) &&
    (x.testBit 87867 != y.testBit 87867)

private theorem finish (t x : Nat) (h : ticks cap t 1 = x)
    (ok : checkRow x = true) : verifies 16 87867 t = true := by
  change checkRow (ticks cap t 1) = true
  exact (congrArg checkRow h).trans ok

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem final_mask : checkRow state58 = true := by decide +kernel

/-- The actual singleton reaches an exact 32-tick repeat through bit 87,867,
with just the highest bit changing at 16 ticks. -/
theorem sixteen : verifies 16 87867 117324 = true :=
  finish 117324 state58 end58 final_mask

#print axioms sixteen
end W51.Gap16Packed.Chain
