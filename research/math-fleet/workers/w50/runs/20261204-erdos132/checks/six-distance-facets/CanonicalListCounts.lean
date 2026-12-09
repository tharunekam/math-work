import Mathlib.Data.Finset.Dedup
import CompleteOrientations
import WholeColouringObstructions
import OMAStatements.S_erdos_132

namespace Erdos132.SixColourFacets

open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

noncomputable def edgeDistance (e : EuclideanPlane × EuclideanPlane) : ℝ :=
  dist e.1 e.2

/-- Measuring the unordered edges in any duplicate-free enumeration gives
the precise multiplicity used in the upstream Erdős 132 statement. -/
theorem measured_eq_multiplicity (A : Finset EuclideanPlane)
    (vs : List EuclideanPlane) (unique : vs.Nodup) (same : ∀ x, x ∈ vs ↔ x ∈ A) (d : ℝ) :
    measured vs edgeDistance d = pairMultiplicity A d := by
  classical
  let pairs := upperPairs vs
  have complete : (pairs ++ pairs.map Prod.swap).Perm A.offDiag.toList := by
    apply complete_orientations vs unique
    · exact A.offDiag.nodup_toList
    · intro x y
      simp only [Finset.mem_toList, Finset.mem_offDiag, same]
  let isD := fun (e : EuclideanPlane × EuclideanPlane) => decide (dist e.1 e.2 = d)
  let selected := A.offDiag.toList.filter isD
  have fset : selected.toFinset = A.offDiag.filter (fun e => dist e.1 e.2 = d) := by
    ext e
    simp [selected,isD]
  have nd : selected.Nodup := by
    exact List.Nodup.filter _ A.offDiag.nodup_toList
  have count : (A.offDiag.filter (fun e => dist e.1 e.2=d)).card = selected.length := by
    rw [← fset]
    exact List.toFinset_card_of_nodup nd
  have reverse : ((pairs.map Prod.swap).filter isD).length = (pairs.filter isD).length := by
    rw [List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro e _
    simp only [Function.comp_apply,isD,Prod.fst_swap,Prod.snd_swap,dist_comm e.2 e.1]
  have split := (complete.filter isD).length_eq
  change ((pairs ++ pairs.map Prod.swap).filter isD).length = selected.length at split
  rw [List.filter_append,List.length_append,reverse] at split
  change (pairs.filter isD).length = (A.offDiag.filter (fun e => dist e.1 e.2 = d)).card / 2
  rw [count]
  omega

theorem measured_sites (A : Finset EuclideanPlane) (d : ℝ) :
    measured A.toList edgeDistance d = pairMultiplicity A d :=
  measured_eq_multiplicity A A.toList A.nodup_toList (by simp) d

theorem measured_erased_sites (A : Finset EuclideanPlane) (v : EuclideanPlane) (d : ℝ) :
    measured (deleteSite v A.toList) edgeDistance d = pairMultiplicity (A.erase v) d := by
  classical
  apply measured_eq_multiplicity
  · exact List.Nodup.filter _ A.nodup_toList
  · intro x
    simp [deleteSite, and_comm]

/-- The geometric input comprises only the actual unordered distance
histograms on the twelve-site deletions. -/
theorem exclude_thirteen_canonical_histograms (A : Finset EuclideanPlane) (size : A.card = 13)
    (d : ℝ) (others : List ℝ) (distinct : (d::others).Nodup)
    (positive : 0 < pairMultiplicity A d) (small : pairMultiplicity A d ≤ 13)
    (heavy : ∀ k ∈ others, 14 ≤ pairMultiplicity A k)
    (classified : ∀ v ∈ A, ∃ row ∈ spectra12,
      row.Perm (pairMultiplicity (A.erase v) d ::
        (List.replicate (5-others.length) 0 ++ others.map (pairMultiplicity (A.erase v))))) :
    False := by
  apply exclude_thirteen_colouring A.toList A.nodup_toList (by simpa using size) edgeDistance d others distinct
  · simpa only [measured_sites] using positive
  · simpa only [measured_sites] using small
  · simpa only [measured_sites] using heavy
  · intro v hv
    obtain ⟨row,listed,perm⟩ := classified v (by simpa using hv)
    refine ⟨row,listed,?_⟩
    have erased : measured (deleteSite v A.toList) edgeDistance = pairMultiplicity (A.erase v) :=
      funext (measured_erased_sites A v)
    rwa [erased]

/-- The six-colour fourteen-site boundary from the actual unordered distance
histograms on the thirteen-site deletions. -/
theorem exclude_fourteen_canonical_histograms (A : Finset EuclideanPlane) (size : A.card = 14)
    (d h : ℝ) (others : List ℝ) (distinct : (d::h::others).Nodup)
    (positive : 0 < pairMultiplicity A d) (small : pairMultiplicity A d ≤ 14)
    (common : 15 ≤ pairMultiplicity A h)
    (heavy : ∀ k ∈ others, 15 ≤ pairMultiplicity A k ∧ pairMultiplicity A k ≤ pairMultiplicity A h)
    (classified : ∀ v ∈ A, ∃ row ∈ spectra13,
      row.Perm (pairMultiplicity (A.erase v) d :: pairMultiplicity (A.erase v) h ::
        others.map (pairMultiplicity (A.erase v)))) : False := by
  apply exclude_fourteen_colouring A.toList A.nodup_toList (by simpa using size) edgeDistance d h others distinct
  · simpa only [measured_sites] using positive
  · simpa only [measured_sites] using small
  · simpa only [measured_sites] using common
  · simpa only [measured_sites] using heavy
  · intro v hv
    obtain ⟨row,listed,perm⟩ := classified v (by simpa using hv)
    refine ⟨row,listed,?_⟩
    have erased : measured (deleteSite v A.toList) edgeDistance = pairMultiplicity (A.erase v) :=
      funext (measured_erased_sites A v)
    rwa [erased]

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.measured_eq_multiplicity
#print axioms Erdos132.SixColourFacets.measured_erased_sites
#print axioms Erdos132.SixColourFacets.exclude_thirteen_canonical_histograms
#print axioms Erdos132.SixColourFacets.exclude_fourteen_canonical_histograms
