import TenPhysicalProfile

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.ElevenAxialCharts (Hue)
open Erdos132.ElevenTemplateBudget
open Erdos132.TwelveTriangular (lengths)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped BigOperators Classical

private theorem entry_le_max (f : Hue → ℕ) (i : Hue) :
    f i ≤ (extremes (counts f)).2 := by
  fin_cases i <;> simp only [extremes,counts] <;> omega

private theorem max_le_of_entries (f : Hue → ℕ) {M : ℕ} (h : ∀ i, f i ≤ M) :
    (extremes (counts f)).2 ≤ M := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  simp only [extremes,counts]
  omega

private theorem squares (f : Hue → ℕ) : (Nontriangular.signature (counts f)).2 =
    ∑ i : Hue, f i*f i := by
  simp [Nontriangular.signature,counts,Fin.sum_univ_succ] <;> omega

/-- Relabelling the five measured lengths preserves both coordinates of the
deletion invariant, for arbitrary multiplicities. -/
theorem relabel_signature (f : Hue → ℕ) (e : Hue ≃ Hue) :
    Nontriangular.signature (counts (fun i => f (e i))) = Nontriangular.signature (counts f) := by
  apply Prod.ext
  · apply Nat.le_antisymm
    · exact max_le_of_entries _ (fun i => entry_le_max f (e i))
    · apply max_le_of_entries
      intro i
      simpa using entry_le_max (fun j => f (e j)) (e.symm i)
  · rw [squares,squares]
    exact Fintype.sum_equiv e (fun i => f (e i)*f (e i)) (fun i => f i*f i) (fun _ => rfl)

/-- A ten-point deletion with a physical nontriangular profile has one of
the four signatures in any common numbering of the distances. -/
theorem signature_of_profile {A : Finset Plane} (profile : HasProfile A) (labels : Hue ≃ lengths A) :
    Nontriangular.signature (counts (fun h => pairMultiplicity A (labels h).val)) ∈
      Nontriangular.signatures := by
  classical
  obtain ⟨m,hm,_,d,base,_⟩ := profile
  have expected := Nontriangular.listed_signature m hm
  rw [base] at expected
  let e : Hue ≃ Hue := labels.trans d.symm
  have swap := relabel_signature (fun h => pairMultiplicity A (d h).val) e
  have eq : (fun h => pairMultiplicity A (d (e h)).val) =
      (fun h => pairMultiplicity A (labels h).val) := by
    funext h
    simp [e]
  rw [eq] at swap
  rwa [swap]

end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.signature_of_profile
