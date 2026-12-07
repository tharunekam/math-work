module
prelude
public import ExactGapCounting

@[expose] public section
namespace Erdos41.GapSumsetCorrection
open ListTripleBridge ExactGapCounting

/-- Original lower endpoints which are also chosen anchors. -/
def cancelled (T G : Finset Nat) (z : Nat → Nat) : Finset Nat :=
  G.filter fun d => z d∈T

noncomputable def outside (P : Nat → Prop) (T G : Finset Nat) : Finset Nat := by
  classical
  exact ((T ×ˢ G).image value).filter (fun v => ¬P v)

/-- Complete cardinal identity for arbitrary finite choices of both anchors and positive gaps. -/
theorem count (P : Nat → Prop) (b3 : Unique P) (T G : Finset Nat) (z : Nat → Nat)
    (old : ∀ x ∈ T, P x) (edges : ∀ d ∈ G, 0<d ∧ P (z d) ∧ P (z d+d)) :
    T.card*G.card =
      (outside P T G).card + (flips T G z).card + (cancelled T G z).card := by
  classical
  let I := (cancelled T G z).image (fun d => (z d,d))
  have deleted {x d : Nat} : (x,d) ∈ I ↔ d∈G ∧ z d∈T ∧ x=z d := by
    constructor
    · intro mem
      obtain ⟨e,he,eq⟩ := Finset.mem_image.mp mem
      have same := congrArg Prod.snd eq
      change e=d at same
      subst e
      obtain ⟨hd,ht⟩ := Finset.mem_filter.mp he
      exact ⟨hd,ht,(congrArg Prod.fst eq).symm⟩
    · rintro ⟨hd,ht,rfl⟩
      exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩,rfl⟩
  have sub : I ⊆ T ×ˢ G := by
    rintro ⟨x,d⟩ mem
    obtain ⟨hd,ht,rfl⟩ := deleted.mp mem
    exact Finset.mem_product.mpr ⟨ht,hd⟩
  have diff : (T ×ˢ G) \ I = proper T G z := by
    ext ⟨x,d⟩
    constructor
    · intro h
      obtain ⟨p,ne⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ht,hg⟩ := Finset.mem_product.mp p
      exact Finset.mem_filter.mpr ⟨p,fun eq => ne (deleted.mpr ⟨hg,eq ▸ ht,eq⟩)⟩
    · intro h
      obtain ⟨p,ne⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨p,fun hi => ne (deleted.mp hi).2.2⟩
  have image : (proper T G z).image value = outside P T G := by
    ext v
    constructor
    · intro mem
      obtain ⟨⟨x,d⟩,hr,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨p,ne⟩ := Finset.mem_filter.mp hr
      obtain ⟨ht,hg⟩ := Finset.mem_product.mp p
      obtain ⟨pos,za,va⟩ := edges d hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,d),p,rfl⟩,fun h =>
        ne ((GapTranslateFibres.hits b3 (old x ht) za va pos).mp h)⟩
    · intro mem
      obtain ⟨all,ne⟩ := Finset.mem_filter.mp mem
      obtain ⟨⟨x,d⟩,p,rfl⟩ := Finset.mem_image.mp all
      obtain ⟨ht,hg⟩ := Finset.mem_product.mp p
      obtain ⟨pos,za,va⟩ := edges d hg
      refine Finset.mem_image.mpr ⟨(x,d),Finset.mem_filter.mpr ⟨p,?_⟩,rfl⟩
      exact fun eq => ne ((GapTranslateFibres.hits b3 (old x ht) za va pos).mpr eq)
  have iCard : I.card = (cancelled T G z).card :=
    Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)
  have exactCount := ExactGapCounting.card_identity P b3 T G z old edges
  rw [image] at exactCount
  have split := Finset.card_sdiff_add_card_eq_card sub
  rw [diff,iCard,Finset.card_product,exactCount] at split
  exact split.symm

end Erdos41.GapSumsetCorrection
#print axioms Erdos41.GapSumsetCorrection.count
