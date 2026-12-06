import ThirteenAllNineOrbits
import NineCorePhysicalSpectrum

namespace Erdos132.NineCorePhysicalCensus
open Erdos132.ThirteenCuts (Vertex Cut allInputs)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane)

theorem all_1129 {q : Cut} (listed : ∃ block ∈ allInputs, q ∈ block) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code q.word e=code q.word g ↔ radius f e=radius f g) :
    ∃ scale : ℝ, 0<scale ∧ ∀ t : ℝ, t∈Erdos132.NineCorePhysicalSpectrum.squaredSpectrum f ↔
      ∃ a ∈ ([1,3,4,7,9,12,13] : List ℕ), t=scale*(a : ℝ) :=
  Erdos132.NineCorePhysicalSpectrum.exact (Erdos132.ThirteenNineOrbit.all_cuts listed) f physical
end Erdos132.NineCorePhysicalCensus
#print axioms Erdos132.NineCorePhysicalCensus.all_1129
