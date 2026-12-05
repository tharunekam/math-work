prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r6 : List (List Nat) := unpack 26 0x5f61675d5f655b5d63595d67595b61576367575b6557595f55616555596355575d536567535f6353576153555b516365515d61515b6751555f5153594f61634f5b5f4f59654f55674f535d4f5157
theorem ok6 : Good r6 m6 m7 26 := by
  constructor <;> decide +kernel
def p6 : Plane := ⟨[79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103], r6⟩
theorem plane6 : closedPlane p6 = true := by decide +kernel
end MO460505.Ambient.G0
