prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r2 : List (List Nat) := unpack 26 0x2b2d33292b3127292f25293325272d232f3323273123252b212d3121252f2123291f31331f2b2f1f232d1f21271d2f311d292d1d27331d212b1d1f251b2d2f1b272b1b25311b21331b1f291b1d23
theorem ok2 : Good r2 m2 m3 26 := by
  constructor <;> decide +kernel
def p2 : Plane := ⟨[27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51], r2⟩
theorem plane2 : closedPlane p2 = true := by decide +kernel
end MO460505.Ambient.G0
