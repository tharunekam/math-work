import ThirteenOrbitCoverage
import ThirteenHighestDistances

namespace Erdos132.ThirteenHighestDistances
open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.PhysicalRareRanks (spectrum)
open Erdos132.WordFrequency (census)
open OMA.S_erdos_132 (rareDistances)

theorem all_10099 {word : ℕ} (listed : ∃ b ∈ census, ∃ p ∈ b, word∈p) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code word e=code word g ↔ radius f e=radius f g)
    {d : ℝ} (live : d∈spectrum (univ.map f))
    (rank : ((spectrum (univ.map f)).filter (fun t => d<t)).card≤2) : d∈rareDistances (univ.map f) :=
  top_three (Erdos132.ThirteenWordOrbit.complete listed) f physical live rank

end Erdos132.ThirteenHighestDistances
#print axioms Erdos132.ThirteenHighestDistances.all_10099
