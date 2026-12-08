import PlanarGram
import Mathlib

namespace Erdos132.ThreeSpokeBatch
open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def crossLengths (S : Finset Plane) (g : Plane→Fin 4) : Finset ℝ :=
  (S.offDiag.filter (fun e=>g e.1≠g e.2)).image (fun e=>dist e.1 e.2)

end Erdos132.ThreeSpokeBatch
