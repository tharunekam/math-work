import ThirteenOrbitCoverage
import ThirteenOrbitIdentification

namespace Erdos132.ThirteenClassifiedCensus

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.ReindexedPattern (Matches)
open Erdos132.WordFrequency (census)
open Erdos132.ThirteenWordOrbit (representative)

theorem exactly_one_class {w : ℕ} (mem : ∃ b ∈ census, ∃ p ∈ b, w ∈ p) :
    ∃! i : Fin 325, ∃ σ : Equiv.Perm Vertex, Matches (representative i) w σ :=
  Erdos132.ThirteenOrbitIdentification.unique_representative (Erdos132.ThirteenWordOrbit.complete mem)

end Erdos132.ThirteenClassifiedCensus
#print axioms Erdos132.ThirteenClassifiedCensus.exactly_one_class
