import ThirteenOrbitGeometry
import ThirteenFingerprintSeparation

namespace Erdos132.ThirteenOrbitIdentification

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code)
open Erdos132.ReindexedPattern (edge Matches)
open Erdos132.ThirteenWordOrbit (Covered representative)
open Erdos132.ThirteenFingerprint (digit fingerprint Preserves recover)

private def sortedEdge (i j : Vertex) (ne : i≠j) : Edge :=
  if h : i<j then ⟨(i,j),h⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ne)⟩

private theorem undirected (w i j : ℕ) :
    Erdos132.ThirteenWordOrbit.colour w i j=Erdos132.ThirteenWordOrbit.colour w j i := by
  simp only [Erdos132.ThirteenWordOrbit.colour,min_comm i j,max_comm i j]

private theorem sorted_code (w : ℕ) (i j : Vertex) (ne : i≠j) :
    (digit w i j).val=code w (sortedEdge i j ne) := by
  rw [←Erdos132.ThirteenWordOrbit.ordered]
  by_cases h : i<j
  · simp only [sortedEdge,dif_pos h,digit]
  · simp only [sortedEdge,dif_neg h,digit]
    exact undirected _ _ _

private theorem changed_code (w : ℕ) (σ : Equiv.Perm Vertex) (i j : Vertex) (ne : i≠j) :
    (digit w (σ i) (σ j)).val=code w (edge σ (sortedEdge i j ne)) := by
  rw [Erdos132.ThirteenWordOrbit.transported]
  by_cases h : i<j
  · simp only [sortedEdge,dif_pos h,digit]
  · simp only [sortedEdge,dif_neg h,digit]
    exact undirected _ _ _

theorem preserves {r w : ℕ} {σ : Equiv.Perm Vertex} (h : Matches r w σ) : Preserves r w σ := by
  intro i j a b ij ab
  simp only [Fin.ext_iff]
  rw [sorted_code r i j ij,sorted_code r a b ab,changed_code w σ i j ij,changed_code w σ a b ab]
  exact h (sortedEdge i j ij) (sortedEdge a b ab)

theorem recover_of_matches {i : Fin 325} {w : ℕ} {σ : Equiv.Perm Vertex}
    (h : Matches (representative i) w σ) : recover (fingerprint w)=some i := by
  rw [←Erdos132.ThirteenFingerprint.invariant (preserves h)]
  exact Erdos132.ThirteenFingerprint.recovered i

/-- The actual vertex- and colour-unlabelled equality profile identifies a unique representative.
Its index is recovered from a single integer computed on the measured word. -/
theorem unique_representative {w : ℕ} (covered : Covered w) :
    ∃! i : Fin 325, ∃ σ : Equiv.Perm Vertex, Matches (representative i) w σ := by
  obtain ⟨i,c,h⟩ := covered
  have original := Erdos132.ThirteenWordOrbit.matches h
  refine ⟨i, ⟨Erdos132.ThirteenWordOrbit.permutation h,original⟩, ?_⟩
  rintro j ⟨σ,other⟩
  exact Option.some.inj ((recover_of_matches other).symm.trans (recover_of_matches original))

end Erdos132.ThirteenOrbitIdentification
#print axioms Erdos132.ThirteenOrbitIdentification.preserves
#print axioms Erdos132.ThirteenOrbitIdentification.recover_of_matches
#print axioms Erdos132.ThirteenOrbitIdentification.unique_representative
