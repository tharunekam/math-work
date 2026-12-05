prelude
import Masks0
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def r0 : List (List Nat) := unpack 26 0x2f5b792f47552f3b6729556729475b235b6723557923293b1b67791b555b1b3b47193b5b192979192347191b2f154767153b7915292f151b23151955074779073b5507232f071b2907196707155b
theorem ok0 : Good r0 m0 m1 26 := by
  constructor <;> decide +kernel
def p0 : Plane := ⟨[7, 21, 25, 27, 35, 41, 47, 59, 71, 85, 91, 103, 121], r0⟩
theorem plane0 : closedPlane p0 = true := by decide +kernel
def r1 : List (List Nat) := unpack 26 0x305c7a304856303c682a56682a485c245c6824567a242a3c1c687a1c565c1c3c481a3c5c1a2a7a1a24481a1c30164868163c7a162a30161c24161a5608487a083c56082430081c2a081a6808165c
theorem ok1 : Good r1 m1 m2 26 := by
  constructor <;> decide +kernel
def p1 : Plane := ⟨[8, 22, 26, 28, 36, 42, 48, 60, 72, 86, 92, 104, 122], r1⟩
theorem plane1 : closedPlane p1 = true := by decide +kernel
end MO460505.Ambient.G0
