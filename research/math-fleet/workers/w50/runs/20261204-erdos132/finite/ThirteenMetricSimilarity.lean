import ComplexMetricSimilarity
import CyclicRimGeometry
import ThirteenMetricRigidity

namespace Erdos132.ThirteenMetricSimilarity

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.CyclicRimGeometry (complex complex_injective distance_coordinates)
open Erdos132.ComplexMetricSimilarity (Similar)

/-- For every triangular class, a single direct or reflected similarity
matches all thirteen labelled sites of any two physical realizations. -/
theorem triangular (i : Fin 325) (n151 : i ≠ 151) (n213 : i ≠ 213) (n214 : i ≠ 214)
    (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code (representative i) e = code (representative i) h ↔ radius f e = radius f h)
    (pg : ∀ e h : Edge, code (representative i) e = code (representative i) h ↔ radius g e = radius g h) :
    Similar (fun j => complex (f j)) (fun j => complex (g j)) := by
  obtain ⟨s,_,law⟩ := Erdos132.ThirteenMetricRigidity.triangular i n151 n213 n214 f g pf pg
  apply Erdos132.ComplexMetricSimilarity.of_squared _ _ (0 : Vertex) (1 : Vertex)
    (complex_injective.ne (f.injective.ne (by decide)))
    (complex_injective.ne (g.injective.ne (by decide))) (s^2)
  intro a b
  rw [distance_coordinates,distance_coordinates,law a b,mul_pow]

end Erdos132.ThirteenMetricSimilarity
#print axioms Erdos132.ThirteenMetricSimilarity.triangular
