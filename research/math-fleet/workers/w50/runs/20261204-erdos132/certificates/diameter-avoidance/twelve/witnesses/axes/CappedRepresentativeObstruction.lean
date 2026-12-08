prelude
import CappedScalarReject
import CappedNonsingularWitnesses

namespace Erdos132.CappedAxisWords
open Lean.Grind
open Erdos132.CappedSparseRows
open Erdos132.FourCoefficient.Scalar (equation)

/-- The thirteen rows at every residual representative have no common physical
parameter values in a characteristic-zero field once X,Y differ from 0 and 1. -/
theorem no_representative_rows {R : Type u} [Field R] [IsCharP R 0]
    (c : Shape) (i : Nat) (hi : i < (representatives c).size) (t X Y : R)
    (root : equation (modulus c) t = 0) (x0 : X ≠ 0) (y0 : Y ≠ 0)
    (x1 : X ≠ 1) (y1 : Y ≠ 1) :
    ¬ ∀ j, j < 13 → Scalar.value t X Y
      (row c (representative c i) j (frame c (representative c i))) = 0 := by
  intro physical
  obtain ⟨p,hc,hw,verified,nonsingular⟩ := representative_nonsingular_witness c i hi
  apply Scalar.reject_witness p verified nonsingular t X Y (by simpa only [hc] using root)
    x0 y0 x1 y1
  simpa only [hc,hw] using physical

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.no_representative_rows
