import FleetHelpers.HighCodegreeTen
import FleetHelpers.SevenRootLoss
import FleetHelpers.SevenCodegreeCover

namespace FleetHelpers.CodegreeSpectrumTen
open Finset
open FleetHelpers
open FleetHelpers.PrescribedCodegreeTen
open FleetHelpers.HighCodegreeTen
open FleetHelpers.PairStarRestoration
open FleetHelpers.TenRootLinks
open FleetHelpers.SevenRootLoss
open FleetHelpers.MaxEightLink

private theorem coverSet (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4) (w : Fin 8) :
    ∃ D : Finset (Fin 8),w∉D ∧ D.card≤(blanks F w).card+(deficient F w).card ∧
      ∀ T∈core F,w∈T → ∃ x∈T,x∈D := by
  classical
  let B := blanks F w
  have isPair (p : {T // T∈B}) : p.val∈inside w := (mem_sdiff.mp p.property).1
  have nonempty (p : {T // T∈B}) : p.val.Nonempty := by
    apply Finset.card_pos.mp
    rw [(mem_powersetCard.mp (isPair p)).2]
    decide
  let choose := fun p : {T // T∈B} => p.val.min' (nonempty p)
  have hit (p : {T // T∈B}) : choose p∈p.val := Finset.min'_mem _ _
  let picked := B.attach.image choose
  let D := picked∪deficient F w
  have pickedInside : picked⊆W w := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact (mem_powersetCard.mp (isPair p)).1 (hit p)
  have good : D⊆W w := union_subset pickedInside (sdiff_subset)
  have outside : w∉D := fun hw => (mem_erase.mp (good hw)).1 rfl
  have cs : picked.card≤B.card := by
    have q := (Finset.card_image_le : (B.attach.image choose).card≤B.attach.card)
    simpa using q
  have unionBound := card_union_le picked (deficient F w)
  have costD : D.card≤(blanks F w).card+(deficient F w).card := by
    change (picked∪deficient F w).card≤B.card+(deficient F w).card
    omega
  refine ⟨D,outside,costD,?_⟩
  intro T ht hw
  rcases oldEdgeCovered F safe w T ht hw with blank|left
  · let p : {T // T∈B} := ⟨T.erase w,blank⟩
    refine ⟨choose p,(mem_erase.mp (hit p)).2,mem_union_left _ ?_⟩
    exact mem_image.mpr ⟨p,mem_attach _ _,rfl⟩
  · obtain ⟨v,hT,defect⟩ := left
    exact ⟨v,hT,mem_union_right _ defect⟩

theorem noSeventyFiveAtSeven (F : Family) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (c : (coedges F 0 1).card=7)
    (size : F.card=75) : False := by
  classical
  have starSize : (starSet F).card=7 := (starCard F u).trans c
  obtain ⟨w,off⟩ : ∃ w : Fin 8,w∉starSet F := by
    by_contra! allIn
    have eq : starSet F=univ := by ext i; simp [allIn i]
    rw [eq] at starSize
    norm_num at starSize
  have setEq : starSet F=W w := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun eq => off (eq ▸ hx),mem_univ _⟩
    · rw [(geometry w).2.2.2.1,starSize]
  have budget := cost F safe w setEq
  obtain ⟨D,exclude,dc,meets⟩ := coverSet F safe w
  have oldSafe := safeCore F safe
  have oldUniform := uniformCore F
  have cap := (belowExtremal _ oldUniform oldSafe).trans FleetHelpers.SmallOrders.extremal_eight.le
  have part := decomposition F u
  let ell := 35-((link F 0).card+(link F 1).card)
  have edgeCount : (core F).card=33+ell := by dsimp [ell]; omega
  exact FleetHelpers.SevenCodegreeCover.cannotCover ell (by omega) (core F) w oldUniform oldSafe
    edgeCount D exclude (by dsimp [ell]; omega) meets

theorem seven : prescribed 7=74 := by
  classical
  have witness : 74≤prescribed 7 := lower (3 : Fin 5)
  apply Nat.le_antisymm _ witness
  unfold prescribed Hypergraph.extremalNumber
  apply sup_le
  intro F hf
  obtain ⟨ss,safe,c⟩ := mem_filter.mp hf
  have unif : F.IsUniform 3 := fun _ ht => (mem_powersetCard.mp ((mem_powerset.mp ss) ht)).2
  have cap := (belowExtremal _ unif safe).trans FleetHelpers.extremal_ten_upper
  have forbidden := noSeventyFiveAtSeven F unif safe c
  omega

theorem beyond (c : Nat) (large : 9≤c) : prescribed c=0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold prescribed Hypergraph.extremalNumber
  apply sup_le
  intro F hf
  obtain ⟨ss,_,count⟩ := mem_filter.mp hf
  have u : F.IsUniform 3 := fun _ hT => (mem_powersetCard.mp ((mem_powerset.mp ss) hT)).2
  have equal := starCard F u
  have atMost := Finset.card_le_card (show starSet F⊆(univ : Finset (Fin 8)) from subset_univ _)
  simp only [card_univ,Fintype.card_fin] at atMost
  omega

def maximum : Nat → Nat
  | 0 => 72 | 1 => 73 | 2 => 74 | 3 => 75 | 4 => 75 | 5 => 75 | 6 => 75 | 7 => 74 | 8 => 72 | _ => 0

theorem all (c : Nat) : prescribed c=maximum c := by
  by_cases large : 9≤c
  · have grid : c=(c-9)+9 := by omega
    rw [beyond c large,grid]
    rfl
  · have bounded : c≤8 := by omega
    interval_cases c
    · exact sharp 0 (by decide)
    · exact sharp 1 (by decide)
    · exact sharp 2 (by decide)
    · exact sharp 3 (by decide)
    · exact plateau 4 (by decide) (by decide)
    · exact plateau 5 (by decide) (by decide)
    · exact plateau 6 (by decide) (by decide)
    · exact seven
    · exact completeStar

#print axioms noSeventyFiveAtSeven
#print axioms seven
#print axioms beyond
#print axioms all
end FleetHelpers.CodegreeSpectrumTen
