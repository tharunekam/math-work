import ThirteenOrbitGeometry

namespace Erdos132.ThirteenOrbitRealization

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ReindexedPattern (edge Matches)
open Erdos132.ThirteenWordOrbit (Checked Covered representative)

/-- Every equality and inequality among the 78 distances agrees with the
packed word in a single injectively labelled Euclidean configuration. -/
def HasModel (w : ℕ) : Prop :=
  ∃ f : Vertex ↪ Plane, ∀ e g : Edge, code w e = code w g ↔ radius f e = radius f g

private theorem inverse_edge (σ : Equiv.Perm Vertex) (e : Edge) :
    edge σ (edge σ.symm e) = e := by
  obtain ⟨⟨i,j⟩,ij⟩ := e
  change i < j at ij
  by_cases h : σ.symm i < σ.symm j
  · simp [edge,h,ij]
  · simp [edge,h,ij,not_lt_of_gt ij]

theorem models_iff {r w : ℕ} (σ : Equiv.Perm Vertex) (h : Matches r w σ) :
    HasModel r ↔ HasModel w := by
  constructor
  · rintro ⟨f,physical⟩
    refine ⟨σ.symm.toEmbedding.trans f,?_⟩
    intro e g
    have eq := h (edge σ.symm e) (edge σ.symm g)
    rw [inverse_edge,inverse_edge] at eq
    rw [Erdos132.ReindexedPattern.measure,Erdos132.ReindexedPattern.measure]
    exact eq.symm.trans (physical _ _)
  · rintro ⟨f,physical⟩
    exact ⟨σ.toEmbedding.trans f,Erdos132.ReindexedPattern.reindexed σ h f physical⟩

theorem checked_iff {r w : ℕ} {c : Erdos132.ThirteenWordOrbit.Certificate}
    (cert : Checked w r c) : HasModel r ↔ HasModel w :=
  models_iff (Erdos132.ThirteenWordOrbit.permutation cert) (Erdos132.ThirteenWordOrbit.matches cert)

theorem of_covered (models : ∀ i : Fin 325, HasModel (representative i)) {w : ℕ}
    (covered : Covered w) : HasModel w := by
  obtain ⟨i,c,cert⟩ := covered
  exact (checked_iff cert).mp (models i)

end Erdos132.ThirteenOrbitRealization
#print axioms Erdos132.ThirteenOrbitRealization.models_iff
#print axioms Erdos132.ThirteenOrbitRealization.checked_iff
#print axioms Erdos132.ThirteenOrbitRealization.of_covered
