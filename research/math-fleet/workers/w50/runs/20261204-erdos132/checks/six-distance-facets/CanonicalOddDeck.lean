import EndpointDeletions
import DeletionMeanTransfer
import CappedOddAverages
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.CanonicalOddDeck
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

noncomputable def neighbors (A : Finset Plane) (v : Plane) (d : ℝ) : Finset Plane :=
  (A.erase v).filter (fun w => dist v w=d)

/-- Deleting an actual vertex removes precisely its incident pairs of the
given distance. This also holds for distance zero. -/
theorem erase_add_degree (A : Finset Plane) {v : Plane} (hv : v∈A) (d : ℝ) :
    pairMultiplicity (A.erase v) d+(neighbors A v d).card=pairMultiplicity A d := by
  classical
  let N := neighbors A v d
  let F := fun B : Finset Plane => B.offDiag.filter fun e => dist e.1 e.2=d
  let L := ({v} : Finset Plane) ×ˢ N
  let R := N ×ˢ ({v} : Finset Plane)
  have split : F A=(F (A.erase v)∪L)∪R := by
    ext ⟨x,y⟩
    by_cases xeq : x=v <;> by_cases yeq : y=v <;>
      simp_all [F,L,R,N,neighbors,mem_offDiag,dist_comm,ne_comm,and_assoc]
  have left : Disjoint (F (A.erase v)) L := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hf hl
    have hx := (mem_offDiag.mp (mem_filter.mp hf).1).1
    exact (mem_erase.mp hx).1 (mem_singleton.mp (mem_product.mp hl).1)
  have right : Disjoint (F (A.erase v)∪L) R := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ h hr
    have ey : y=v := mem_singleton.mp (mem_product.mp hr).2
    rcases mem_union.mp h with hf|hl
    · exact (mem_erase.mp (mem_offDiag.mp (mem_filter.mp hf).1).2.1).1 ey
    · have hy : y∈N := (mem_product.mp hl).2
      exact (mem_erase.mp (mem_filter.mp hy).1).1 ey
  have count := congrArg Finset.card split
  rw [card_union_of_disjoint right,card_union_of_disjoint left] at count
  have lc : L.card=N.card := by simp [L]
  have rc : R.card=N.card := by simp [R]
  have whole : (F A).card=2*pairMultiplicity A d := (ThirteenFrequency.twice_frequency A d).symm
  have reduced : (F (A.erase v)).card=2*pairMultiplicity (A.erase v) d :=
    (ThirteenFrequency.twice_frequency (A.erase v) d).symm
  rw [whole,reduced,lc,rc] at count
  change _+N.card=_
  omega

/-- Restoring one site adds at most one neighbor to any monochromatic star. -/
theorem degree_le_erase_add (A : Finset Plane) (v w : Plane) (d : ℝ) :
    (neighbors A w d).card≤(neighbors (A.erase v) w d).card+1 := by
  classical
  have erase : neighbors (A.erase v) w d=(neighbors A w d).erase v := by
    ext x
    simp [neighbors,and_assoc,and_left_comm,and_comm]
  rw [erase]
  have h := pred_card_le_card_erase (s:=neighbors A w d) (a:=v)
  omega

/-- The upper frequency cap forces the number of distances to attain k.
With at most k−1 hues the pair count falls short by three. -/
theorem exact_hues (A : Finset Plane) {k : Nat} (hk : 1≤k) (size : A.card=2*k+1)
    (few : (spectrum A).card≤k) (cap : ∀ d∈spectrum A,pairMultiplicity A d≤2*k+3) :
    (spectrum A).card=k := by
  have total := ThirteenFrequency.total A
  rw [size] at total
  simp only [Nat.add_sub_cancel] at total
  by_contra ne
  have below : (spectrum A).card≤k-1 := by omega
  have ub : (∑ d∈spectrum A,pairMultiplicity A d)≤∑ _d∈spectrum A,2*k+3 := sum_le_sum cap
  simp only [sum_const,nsmul_eq_mul] at ub
  have prod := Nat.mul_le_mul_right (2*k+3) below
  have pred : k-1+1=k := by omega
  nlinarith [congrArg (fun j : Nat => j*(2*k+3)) pred]

def Uniform (A B : Finset Plane) (k : Nat) : Prop :=
  ∀ d∈spectrum A, pairMultiplicity B d=2*k-1

def DiameterProfile (A B : Finset Plane) (k : Nat) : Prop :=
  ∃ e∈spectrum A, ∀ d∈spectrum A, pairMultiplicity B d=if d=e then k else 2*k

private theorem sum_labels {α : Type*} {m : Nat} {s : Finset α}
    (e : Fin m ≃ s) (f : α → Nat) : (∑ i,f (e i))=∑ x∈s,f x := by
  calc (∑ i,f (e i)) = ∑ x : s, f x := e.sum_comp (fun x : s => f x)
       _ = _ := Finset.sum_coe_sort s f

/-- Canonical pair multiplicities and geometric stars suffice. The two
permitted profiles are intrinsic to each deletion of the original point
set, and the valence bound is needed only in a diameter-profile deletion. -/
theorem odd_parent (A : Finset Plane) {k : Nat} (hk : 5≤k)
    (size : A.card=2*k+1) (few : (spectrum A).card≤k)
    (cap : ∀ d∈spectrum A, pairMultiplicity A d≤2*k+3)
    (profiles : ∀ v∈A, Uniform A (A.erase v) k ∨ DiameterProfile A (A.erase v) k)
    (polygon : ∀ v∈A, DiameterProfile A (A.erase v) k →
      ∀ w∈A.erase v, ∀ d∈spectrum A, (neighbors (A.erase v) w d).card≤2) :
    (∀ d∈spectrum A, pairMultiplicity A d=2*k+1) ∧
    (∀ v∈A, Uniform A (A.erase v) k) ∧
    (∀ v∈A, ∀ d∈spectrum A,(neighbors A v d).card=2) := by
  classical
  have levels := exact_hues A (by omega) size few cap
  let site : Fin (2*k+1) ≃ A := (Finset.equivFinOfCardEq size).symm
  let hue : Fin k ≃ spectrum A := (Finset.equivFinOfCardEq levels).symm
  let f := fun c : Fin k => pairMultiplicity A (hue c)
  let t := fun (i : Fin (2*k+1)) (c : Fin k) => pairMultiplicity (A.erase (site i)) (hue c)
  have dia (i : Fin (2*k+1)) : CappedOddAverages.EvenPolygon k (t i) ↔
      DiameterProfile A (A.erase (site i)) k := by
    constructor
    · rintro ⟨c,h⟩
      refine ⟨hue c,(hue c).property,?_⟩
      intro d hd
      obtain ⟨j,eq⟩ := hue.surjective (⟨d,hd⟩ : spectrum A)
      have he : (hue j).val=d := congrArg Subtype.val eq
      have same : j=c ↔ d=(hue c).val := by
        rw [← he]
        exact ⟨fun h=>congrArg (fun a => (hue a).val) h,fun h=>hue.injective (Subtype.ext h)⟩
      simpa only [t,he,same] using h j
    · rintro ⟨d,hd,h⟩
      obtain ⟨c,eq⟩ := hue.surjective (⟨d,hd⟩ : spectrum A)
      have he : (hue c).val=d := congrArg Subtype.val eq
      refine ⟨c,?_⟩
      intro j
      have same : (hue j).val=d ↔ j=c := by
        rw [← he]
        exact ⟨fun h=>hue.injective (Subtype.ext h),fun h=>congrArg (fun a => (hue a).val) h⟩
      simpa only [t,same] using h (hue j) (hue j).property
  have pf (i : Fin (2*k+1)) : CappedOddAverages.Uniform k (t i) ∨ CappedOddAverages.EvenPolygon k (t i) := by
    rcases profiles (site i) (site i).property with u|d
    · exact Or.inl (fun c => u (hue c) (hue c).property)
    · exact Or.inr ((dia i).mpr d)
  have upper (c : Fin k) : f c≤2*k+3 := cap (hue c) (hue c).property
  have sub (i : Fin (2*k+1)) (c : Fin k) : t i c≤f c :=
    EndpointDeletions.multiplicity_mono (erase_subset (site i) A) (hue c)
  have total : (∑ c,f c)=k*(2*k+1) := by
    rw [show (∑ c,f c)=∑ d∈spectrum A,pairMultiplicity A d from sum_labels hue (pairMultiplicity A)]
    have mass := ThirteenFrequency.total A
    rw [size] at mass
    simp only [Nat.add_sub_cancel] at mass
    nlinarith
  have mean (c : Fin k) : (∑ i,t i c)=(2*k-1)*f c := by
    rw [show (∑ i,t i c)=∑ v∈A,pairMultiplicity (A.erase v) (hue c) from
      sum_labels site (fun v => pairMultiplicity (A.erase v) (hue c))]
    rw [SixColourFacets.sum_deleting_multiplicity,size,show 2*k+1-2=2*k-1 by omega]
  have full := CappedOddAverages.all_frequencies hk f t pf upper sub total mean
  have support (i : Fin (2*k+1)) (even : CappedOddAverages.EvenPolygon k (t i))
      (j : Fin (2*k+1)) (ne : j≠i) (c : Fin k) : 2*k-2≤t j c := by
    have apart : (site j).val≠(site i).val := fun h => ne (site.injective (Subtype.ext h))
    have bound := polygon (site i) (site i).property ((dia i).mp even) (site j)
      (mem_erase.mpr ⟨apart,(site j).property⟩) (hue c) (hue c).property
    have changeStar := degree_le_erase_add A (site i) (site j) (hue c)
    have incidence := erase_add_degree A (site j).property (hue c)
    change t j c+(neighbors A (site j) (hue c)).card=f c at incidence
    rw [full] at incidence
    omega
  have uni := CappedOddAverages.all_uniform hk f t pf upper sub total mean support
  have global (d : ℝ) (hd : d∈spectrum A) : pairMultiplicity A d=2*k+1 := by
    obtain ⟨c,hc⟩ := hue.surjective (⟨d,hd⟩ : spectrum A)
    simpa only [f,hc] using full c
  have deck (v : Plane) (hv : v∈A) : Uniform A (A.erase v) k := by
    obtain ⟨i,hi⟩ := site.surjective (⟨v,hv⟩ : A)
    intro d hd
    obtain ⟨c,hc⟩ := hue.surjective (⟨d,hd⟩ : spectrum A)
    simpa only [t,hi,hc] using uni i c
  refine ⟨global,deck,?_⟩
  intro v hv d hd
  have incidence := erase_add_degree A hv d
  rw [global d hd,deck v hv d hd] at incidence
  omega

end Erdos132.CanonicalOddDeck
#print axioms Erdos132.CanonicalOddDeck.erase_add_degree
#print axioms Erdos132.CanonicalOddDeck.exact_hues
#print axioms Erdos132.CanonicalOddDeck.odd_parent
