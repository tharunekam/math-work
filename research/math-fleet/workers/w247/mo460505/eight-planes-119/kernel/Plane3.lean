prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r3 : List (List Nat) := unpack 26 0x2c2e342a2c32282a30262a3426282e24303424283224262c222e3222263022242a203234202c3020242e2022281e30321e2a2e1e28341e222c1e20261c2e301c282c1c26321c22341c202a1c1e24
theorem ok3 : Good r3 m3 m4 26 := by
  constructor <;> decide +kernel
def p3 : Plane := ⟨[28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52], r3⟩
theorem plane3 : closedPlane p3 = true := by decide +kernel
end MO460505.Ambient.G0
