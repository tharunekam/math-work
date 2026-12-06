import ThirteenAllNineOrbits
import ThirteenOrbitGeometry
import ThirteenOrbitRealization

namespace Erdos132.NineCoreCanonicalCount

open Finset
open Erdos132.ThirteenCuts (Vertex Cut allInputs)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.ExtensionCensus (rareCount Plane)
open Erdos132.EqualityPattern (code radius)
open Erdos132.PackedTriangle (Edge)
open OMA.S_erdos_132 (rareDistances)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem checked : Erdos132.ThirteenNineOrbit.indices.all
    (fun i => decide (3 ≤ rareCount 13 7 (representative i))) = true := by decide +kernel

theorem all_1129 {q : Cut} (listed : ∃ group ∈ allInputs, q ∈ group)
    (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code q.word e = code q.word g ↔ radius f e = radius f g) :
    3 ≤ (rareDistances (univ.map f)).card := by
  obtain ⟨i,selected,c,cert⟩ := Erdos132.ThirteenNineOrbit.all_cuts listed
  have counts : 3 ≤ rareCount 13 7 (representative i) :=
    of_decide_eq_true (List.all_eq_true.mp checked i selected)
  exact Erdos132.ReindexedPattern.three_rare (Erdos132.ThirteenWordOrbit.permutation cert)
    (Erdos132.ThirteenWordOrbit.matches cert) f physical counts

end Erdos132.NineCoreCanonicalCount
#print axioms Erdos132.NineCoreCanonicalCount.all_1129
