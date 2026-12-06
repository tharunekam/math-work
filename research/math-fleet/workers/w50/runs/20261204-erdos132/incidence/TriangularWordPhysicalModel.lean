import TriangularWordGeometry
import ThirteenOrbitRealization

namespace Erdos132.TriangularWordPhysicalModel

open Erdos132.ThirteenOrbitRealization (HasModel)
open Erdos132.TriangularWordModels (Model Valid point)
open Erdos132.TriangularModels (distSq)
open Erdos132.TriangularWordGeometry (placement metric)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)

theorem physical (m : Model) (valid : Valid m) : HasModel m.word := by
  let f := placement m valid
  let square (e : Edge) := distSq (point m e.val.1) (point m e.val.2)
  have measured (e : Edge) : (radius f e)^2 = (square e : ℝ) := metric _ _
  have label (e : Edge) : m.palette[code m.word e]? = some (square e) :=
    valid.2.2.2.2.2.2 e.val.1 e.val.2 e.property
  refine ⟨f,?_⟩
  intro e g
  constructor
  · intro codeEq
    have integers : square e = square g := Option.some.inj
      ((label e).symm.trans ((congrArg (fun n : ℕ => m.palette[n]?) codeEq).trans (label g)))
    have squares := (measured e).trans ((congrArg (fun x : ℤ => (x:ℝ)) integers).trans (measured g).symm)
    simpa only [radius,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt squares
  · intro distances
    have casts : (square e : ℝ) = (square g : ℝ) :=
      (measured e).symm.trans ((congrArg (fun x : ℝ => x^2) distances).trans (measured g))
    have same : square e = square g := by exact_mod_cast casts
    have within := (List.getElem?_eq_some_iff.mp (label e)).1
    exact (List.getElem?_inj within valid.2.2.1).mp
      ((label e).trans ((congrArg some same).trans (label g).symm))

end Erdos132.TriangularWordPhysicalModel
#print axioms Erdos132.TriangularWordPhysicalModel.physical
