import PlanarGram
import Mathlib

namespace Erdos132.CircleRowSharp
open Erdos132.PlanarGram

noncomputable def site (i : Fin 4) : Plane := ![!₂[-2,-1],!₂[-2,1],!₂[2,-1],!₂[2,1]] i
noncomputable def extra : Plane := !₂[2,-3]
def box : Fin 4→Fin 4→ℕ :=
  ![![0,4,16,20],![4,0,20,16],![16,20,0,4],![20,16,4,0]]
def outside : Fin 4→ℕ := ![20,32,4,16]

/-- Each of the four rows is a permutation of 0,4,16,20, while
the new row replaces zero by 32. These are actual planar squared distances. -/
theorem witness (i j : Fin 4) :
    sqDist (site i) (site j)=(box i j:ℝ) ∧ sqDist (site i) extra=(outside i:ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [site,extra,box,outside,sqDist_coords]

end Erdos132.CircleRowSharp
#print axioms Erdos132.CircleRowSharp.witness
