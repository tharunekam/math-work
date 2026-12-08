import NearPerfectBudget

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (edges twice_multiplicity)

/-- Deleting one site preserves the multiplicity of a hue absent from all of its spokes. -/
theorem rare_of_absent_spokes {S T : Finset Plane} {X : Plane} {D c : ℝ}
    (sub : T⊆S) (split : ∀ z∈S, z∈T ∨ z=X) (absent : ∀ p∈T, dist p X≠c)
    (covered : ∀ p∈T, ∃ q∈T, dist p q=D) (cap : ∀ p∈T, ∀ q∈T, dist p q≤D)
    (inS : c∈spectrum S) : c∈rareDistances S := by
  classical
  have endpoint (p q : Plane) (pS : p∈S) (qS : q∈S) (ne : p≠q) (rad : dist p q=c) : p∈T := by
    rcases split p pS with pt|px
    · exact pt
    · subst p
      rcases split q qS with qt|qx
      · exact (absent q qt ((dist_comm q X).trans rad)).elim
      · exact (ne qx.symm).elim
  have edgeSub : edges S c ⊆ edges T c := by
    intro e he
    obtain ⟨off,rad⟩ := Finset.mem_filter.mp he
    obtain ⟨pS,qS,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨endpoint _ _ pS qS ne rad,endpoint _ _ qS pS ne.symm ((dist_comm _ _).trans rad),ne⟩,rad⟩
  have inT : c∈spectrum T := by
    obtain ⟨e,off,rad⟩ := Finset.mem_image.mp inS
    have h : e∈edges S c := Finset.mem_filter.mpr ⟨off,rad⟩
    exact Finset.mem_image.mpr ⟨e,(Finset.mem_filter.mp (edgeSub h)).1,rad⟩
  have rareT : c∈rareDistances T := by rw [Erdos132.DiametralSites.rare_eq_spectrum cap covered]; exact inT
  have low := (Finset.mem_filter.mp rareT).2.2
  have twice := Finset.card_le_card edgeSub
  rw [twice_multiplicity S c,twice_multiplicity T c] at twice
  have cards := Finset.card_le_card sub
  exact Finset.mem_filter.mpr ⟨inS,Erdos132.CollinearRare.realized_pos inS,by omega⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.rare_of_absent_spokes
