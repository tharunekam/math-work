prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r4 : List (List Nat) := unpack 26 0x45474d43454b4143493f434d3f41473d494d3d414b3d3f453b474b3b3f493b3d43394b4d394549393d47393b4137494b37434737414d373b4537393f354749354145353f4b353b4d35394335373d
theorem ok4 : Good r4 m4 m5 26 := by
  constructor <;> decide +kernel
def p4 : Plane := ⟨[53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77], r4⟩
theorem plane4 : closedPlane p4 = true := by decide +kernel
end MO460505.Ambient.G0
