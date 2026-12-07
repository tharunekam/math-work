module
prelude
public import SunGlobalFactorial

@[expose] public section
namespace SunA154258.BelowDistance
open GlobalMenuTrial
set_option maxRecDepth 36000
set_option maxHeartbeats 100000000

theorem inverse_below : (numberFactorial*1937942228539)%3887434512859=1 := by decide +kernel
theorem inverse_above : (numberFactorial*3642909325362)%3889269173497=1 := by decide +kernel

#print axioms inverse_below
#print axioms inverse_above
end SunA154258.BelowDistance
