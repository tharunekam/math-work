import ThirteenOrbitCoverage
import ThirteenOrbitIdentification
import ThirteenOrbitSpectrum

namespace Erdos132.ThirteenClassifiedCensus

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ReindexedPattern (Matches)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.WordFrequency (census)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.ThirteenOrbitSpectrum (squaredSpectrum)
open OMA.S_erdos_132 (rareDistances)

theorem exactly_one_class {w : ℕ} (mem : ∃ b ∈ census, ∃ p ∈ b, w ∈ p) :
    ∃! i : Fin 325, ∃ σ : Equiv.Perm Vertex, Matches (representative i) w σ :=
  Erdos132.ThirteenOrbitIdentification.unique_representative (Erdos132.ThirteenWordOrbit.complete mem)

theorem exact_extremal_spectrum {w : ℕ} (mem : ∃ b ∈ census, ∃ p ∈ b, w ∈ p)
    (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code w e = code w g ↔ radius f e = radius f g)
    (small : (rareDistances (univ.map f)).card ≤ 3) :
    ∃ template : List ℕ, (template=[1,3,4,7,9,12] ∨ template=[1,3,4,7,9,12,13]) ∧
      ∃ s : ℝ, 0<s ∧ ∀ t : ℝ, t ∈ squaredSpectrum f ↔ ∃ a ∈ template, t=s*(a : ℝ) :=
  Erdos132.ThirteenOrbitSpectrum.exact_spectrum (Erdos132.ThirteenWordOrbit.complete mem) f physical small

end Erdos132.ThirteenClassifiedCensus
#print axioms Erdos132.ThirteenClassifiedCensus.exactly_one_class
#print axioms Erdos132.ThirteenClassifiedCensus.exact_extremal_spectrum
