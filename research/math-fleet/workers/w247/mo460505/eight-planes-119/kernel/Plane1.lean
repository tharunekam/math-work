prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r1 : List (List Nat) := unpack 26 0x12141a1012180e10160c101a0c0e140a161a0a0e180a0c12081418080c16080a1006181a061216060a1406080e041618041014040e1a04081204060c021416020e12020c1802081a02061002040a
theorem ok1 : Good r1 m1 m2 26 := by
  constructor <;> decide +kernel
def p1 : Plane := ⟨[2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26], r1⟩
theorem plane1 : closedPlane p1 = true := by decide +kernel
end MO460505.Ambient.G0
