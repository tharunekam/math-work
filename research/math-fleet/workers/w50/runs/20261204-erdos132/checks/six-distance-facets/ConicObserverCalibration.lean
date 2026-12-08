import ConicObserverPolynomials

namespace Erdos132.ConicSpokes
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram xrow yrow edge)
open Erdos132.RealRootCover (agree scale mul)

def calibrated (F : Family) (C : Diagram) : Prop :=
  agree (xrow C (originalSite F 0)) []=true ∧ agree (yrow C (originalSite F 0)) []=true ∧
  agree (xrow C (originalSite F 1)) (scale 3 C.common)=true ∧
  agree (yrow C (originalSite F 1)) []=true ∧ agree (xrow C (originalSite F 2)) []=true ∧
  agree (yrow C (originalSite F 2)) (scale 3 C.common)=true ∧
  ∀ n : Fin 7, agree (qp (xrow C n) (yrow C n))
      (mul (scale 9 C.common) (edge F C (originalSite F 0) n))=true

instance (F : Family) (C : Diagram) : Decidable (calibrated F C) := by
  unfold calibrated
  infer_instance

end Erdos132.ConicSpokes
