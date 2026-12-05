import ReindexedPattern
import PhysicalWordFrequency

namespace Erdos132.WordFrequency

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane)
open OMA.S_erdos_132 (rareDistances)

/-- A candidate orbit covers every ordering of its physical sites and every
choice of distinct names for its realized distance classes. -/
theorem realized_orbit {representative measured : ℕ}
    (member : ∃ group ∈ census, ∃ piece ∈ group, representative ∈ piece)
    (σ : Equiv.Perm Vertex) (certificate : Erdos132.ReindexedPattern.Matches representative measured σ)
    (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code measured e = code measured g ↔ radius f e = radius f g) :
    3 ≤ (rareDistances (univ.map f)).card :=
  Erdos132.ReindexedPattern.three_rare σ certificate f physical (verified member)

end Erdos132.WordFrequency
#print axioms Erdos132.WordFrequency.realized_orbit
