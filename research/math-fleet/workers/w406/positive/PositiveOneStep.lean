import MathFleet.W114.PositiveFast

/-! Representative one-step derivations for TheBarLab's registered 19 → 31 → 43
certificate, using W114's prices, charge proof and four-child witness.
The executable sorts are the structural sorts from the W406 continuation. -/
namespace MathFleet.W406.PositiveOneStep
open MathFleet.W114

def factors47 : List ℕ := [13,19,31,43,47]
def expected47 : List PositiveCheck.Child :=
  [(61,1,536870912,[13,19,43,47,61]), (103,1,2147483648,[19,31,43,47,103]),
   (113,0,536870912,[13,31,43,47,113]), (127,1,34359738368,[13,19,31,43,47,127])]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem children47 : PositiveCheck.children 47 1 268435456 factors47 128 = expected47 := by
  decide +kernel

theorem step47 {l : ℕ} (sub : ∀ t ∈ expected47,
    Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) 47 1 268435456 factors47.toFinset := by
  apply PositiveFast.derive_of_checked PositiveFast.row47
  change ∀ t ∈ PositiveCheck.children 47 1 268435456 factors47 128,
    Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset
  rw [children47]
  exact sub

theorem closes113 (l : ℕ) : Derives (l+1) 113 1 33554432
    ([13,31,43,113] : List ℕ).toFinset := by
  apply PositiveFast.derive_of_checked PositiveFast.row113
  simp

end MathFleet.W406.PositiveOneStep
