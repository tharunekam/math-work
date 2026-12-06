import MathFleet.W406.Depth42
import MathFleet.W406.ForcedPath

/-! Necessary fuel for the original finite prime-43 state, combining the
first forced edge with the 42-edge sharp obstruction in its prime-47 arm. -/
namespace MathFleet.W406.UnavoidableDepth
open MathFleet.W114

theorem minimumParentFuel {l : ℕ} (root : HasWitness l 43 2 16777216 {13,19,31,43}) :
    44 ≤ l := by
  have h := hasWitness_derives root
  cases l with
  | zero => exact False.elim h
  | succ t =>
    exact Nat.succ_le_succ (minimumFuel (derives_hasWitness (ForcedPath.state43_forces47 h)))

end MathFleet.W406.UnavoidableDepth
