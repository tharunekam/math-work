prelude
import ExternalMasks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r5 : List (List Nat) := unpack 26 0x46484e44464c42444a40444e4042483e4a4e3e424c3e40463c484c3c404a3c3e443a4c4e3a464a3a3e483a3c42384a4c38444838424e383c46383a4036484a36424636404c363c4e363a4436383e
theorem ok5 : Good r5 m5 m6 26 := by
  constructor <;> decide +kernel
def p5 : Plane := ⟨[54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78], r5⟩
theorem plane5 : closedPlane p5 = true := by decide +kernel
end MO460505.Ambient.G0
