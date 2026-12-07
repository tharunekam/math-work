import Mathlib.Tactic

namespace FleetHelpers.TightCoverMatching
open Finset
variable {V : Type*} [DecidableEq V]

def hits (L : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ T∈L,∃ v∈T,v∈C

theorem chooseCover (L : Finset (Finset V)) (positive : ∀ T∈L,T.Nonempty) :
    ∃ C : Finset V,C.card≤L.card ∧ hits L C := by
  classical
  let pick (T : ↥L) := (positive T.val T.property).choose
  refine ⟨L.attach.image pick,?_,?_⟩
  · have bound : (L.attach.image pick).card≤L.attach.card := card_image_le
    simpa using bound
  · intro T hT
    let t : ↥L := ⟨T,hT⟩
    exact ⟨pick t,(positive T hT).choose_spec,mem_image.mpr ⟨t,mem_attach _ _,rfl⟩⟩

/-- A family of nonempty sets whose minimum transversal has as many elements
as the family is pairwise disjoint. -/
theorem disjointOfTight (L : Finset (Finset V)) (positive : ∀ T∈L,T.Nonempty)
    (tight : ∀ C : Finset V,hits L C → L.card≤C.card) :
    ∀ e∈L,∀ f∈L,e≠f → Disjoint e f := by
  classical
  intro e he f hf different
  apply disjoint_left.mpr
  intro v ve vf
  let rest := (L.erase e).erase f
  have remain (T : Finset V) (hT : T∈rest) : T∈L :=
    (mem_erase.mp (mem_erase.mp hT).2).2
  obtain ⟨small,size,covers⟩ := chooseCover rest (fun T hT => positive T (remain T hT))
  have all : hits L (insert v small) := by
    intro T hT
    by_cases eqe : T=e
    · exact ⟨v,eqe.symm ▸ ve,mem_insert_self _ _⟩
    by_cases eqf : T=f
    · exact ⟨v,eqf.symm ▸ vf,mem_insert_self _ _⟩
    obtain ⟨x,hx,hc⟩ := covers T (mem_erase.mpr ⟨eqf,mem_erase.mpr ⟨eqe,hT⟩⟩)
    exact ⟨x,hx,mem_insert_of_mem hc⟩
  have strict := tight (insert v small) all
  have ins : (insert v small).card ≤ small.card+1 := card_insert_le _ _
  have second : f∈L.erase e := mem_erase.mpr ⟨different.symm,hf⟩
  have one := card_erase_of_mem he
  have two := card_erase_of_mem second
  have enough := card_pos.mpr (show (L.erase e).Nonempty from ⟨f,second⟩)
  change ((L.erase e).erase f).card ≥ small.card at size
  omega

/-- If a duplicated-spoke set D realizes the loss bound with equality,
every blank pair is forced and the forbidden pairs on D form a matching. -/
theorem optimalSpokes (D : Finset V) (L allMissing : Finset (Finset V)) (α : ℕ)
    (positive : ∀ T∈L,T.Nonempty) (blanks : L⊆allMissing)
    (independence : ∀ I : Finset V,I⊆D →
      (∀ T∈L,¬T⊆I) → I.card≤α)
    (equality : D.card=α+allMissing.card) :
    L=allMissing ∧ ∀ e∈L,∀ f∈L,e≠f → Disjoint e f := by
  classical
  have lower (C : Finset V) (cover : hits L C) : allMissing.card≤C.card := by
    have free : ∀ T∈L,¬T⊆D\C := by
      intro T hT subset
      obtain ⟨v,hv,hC⟩ := cover T hT
      exact (mem_sdiff.mp (subset hv)).2 hC
    have cap := independence (D\C) sdiff_subset free
    have subset : D⊆(D\C)∪C := by
      intro v hv
      by_cases hc : v∈C
      · exact mem_union_right _ hc
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hc⟩)
    have size := card_le_card subset
    have bound := card_union_le (D\C) C
    omega
  obtain ⟨C,size,covered⟩ := chooseCover L positive
  have le := lower C covered
  have same := eq_of_subset_of_card_le blanks (le.trans size)
  refine ⟨same,disjointOfTight L positive ?_⟩
  intro A hA
  exact (card_le_card blanks).trans (lower A hA)

#print axioms chooseCover
#print axioms disjointOfTight
#print axioms optimalSpokes
end FleetHelpers.TightCoverMatching
