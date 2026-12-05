prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r0 : List (List Nat) := unpack 26 0x1113190f11170d0f150b0f190b0d13091519090d17090b11071317070b1507090f05171905111505091305070d031517030f13030d1903071103050b011315010d11010b1701071901050f010309
theorem ok0 : Good r0 m0 m1 26 := by
  constructor <;> decide +kernel
def p0 : Plane := ⟨[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25], r0⟩
theorem plane0 : closedPlane p0 = true := by decide +kernel
end MO460505.Ambient.G0
