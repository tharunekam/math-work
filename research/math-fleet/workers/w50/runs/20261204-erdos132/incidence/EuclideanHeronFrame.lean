import HeronFrameTransport
import PlanarGram
import Mathlib.Data.Real.Sqrt

namespace Erdos132.EuclideanHeronFrame
open Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport Erdos132.PlanarGram
theorem metric_frame (k : ℝ) (pos : 0<k) (o b c x y : Plane) :
    Equation (fun i j : Plane => k*(dist i j)^2) o b c x y := by
  let t := Real.sqrt k
  let v (i : Plane) : Vector ℝ := (t*(i 0-o 0),t*(i 1-o 1))
  have root : t^2=k := Real.sq_sqrt pos.le
  have zero : v o=(0,0) := by simp [v]
  have coords (i j : Plane) : squared (v i) (v j)=k*(dist i j)^2 := by
    change _=k*PlanarGram.sqDist i j
    rw [PlanarGram.sqDist_coords]
    calc
      _ = t^2*((i 0-j 0)^2+(i 1-j 1)^2) := by unfold squared; dsimp [v]; ring
      _ = _ := by rw [root]
  have exact_form := of_coordinates v o b c x y zero
  simpa only [coords] using exact_form


end Erdos132.EuclideanHeronFrame
#print axioms Erdos132.EuclideanHeronFrame.metric_frame
