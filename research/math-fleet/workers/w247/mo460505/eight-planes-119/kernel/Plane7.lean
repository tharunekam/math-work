prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r7 : List (List Nat) := unpack 26 0x6062685e60665c5e645a5e685a5c62586468585c66585a60566266565a6456585e54666854606454586254565c526466525e62525c6852566052545a506264505c60505a6650566850545e505258
theorem ok7 : Good r7 m7 m8 26 := by
  constructor <;> decide +kernel
def p7 : Plane := ⟨[80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104], r7⟩
theorem plane7 : closedPlane p7 = true := by decide +kernel
end MO460505.Ambient.G0
