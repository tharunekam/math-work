import FifteenCircleRows

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity)

/-- A new color with ten or more witnesses, after adjoining exactly three
sites to a physical circle, can only be the radius, through the center.
All other outsider rows have capacity two and the outside triangle adds three. -/
theorem circle_new_colour_center {S T : Finset Plane} (sub : T⊆S)
    (three : (S\T).card=3) (O : Plane) (R : ℝ) (circle : ∀z∈T,dist O z=R)
    {d : ℝ} (pos : 0<d) (newColour : d∉spectrum T) (high : 9<pairMultiplicity S d) :
    O∈S\T ∧ d=R := by
  classical
  let E := S\T
  have dis : Disjoint E T := disjoint_left.mpr (fun _ h t=>(mem_sdiff.mp h).2 t)
  have cover : E∪T=S := by
    ext z
    simp only [E,mem_union,mem_sdiff]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact sub h
    · intro h
      by_cases t : z∈T
      · exact Or.inr t
      · exact Or.inl ⟨h,t⟩
  have no : edges T d=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨off,rad⟩ := mem_filter.mp he
    exact newColour (mem_image.mpr ⟨e,off,rad⟩)
  have zero : pairMultiplicity T d=0 := by
    have t := twice_multiplicity T d
    rw [no,card_empty] at t
    omega
  have little : pairMultiplicity E d≤3 := by
    have edgeSub : edges E d⊆E.offDiag := filter_subset _ _
    have upper := card_le_card edgeSub
    rw [twice_multiplicity,offDiag_card] at upper
    change E.card=3 at three
    rw [three] at upper
    omega
  by_contra missing
  have limit (x : Plane) (xe : x∈E) : (T.filter (fun z=>dist x z=d)).card≤2 := by
    by_cases eq : x=O
    · have distinct : R≠d := fun e=>missing ⟨eq ▸ xe,e.symm⟩
      have void : T.filter (fun z=>dist x z=d)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨zt,rad⟩ := mem_filter.mp hz
        exact distinct ((circle z zt).symm.trans (eq ▸ rad))
      rw [void,card_empty];decide
    · exact matching_circle_row_le_two T O x R d eq circle
  have total := matching_union_count E T dis pos
  rw [cover,zero,add_zero] at total
  have bound := sum_le_sum limit
  change E.card=3 at three
  simp only [sum_const,nsmul_eq_mul,three] at bound
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.circle_new_colour_center
