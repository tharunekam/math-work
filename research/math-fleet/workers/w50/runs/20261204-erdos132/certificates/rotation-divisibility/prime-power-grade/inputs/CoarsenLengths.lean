import CongruenceDiameter

namespace Erdos132.CoarsenLengths

open Finset DiameterArc
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- An injective model preserving equal lengths may identify previously different labels.
The complete preimage of a rare class consists entirely of rare classes. -/
theorem pull {A : Finset Plane} (f : Plane → Plane)
    (inj : Set.InjOn f A)
    (copies : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist x y = dist a b →
      dist (f x) (f y) = dist (f a) (f b))
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (h : dist (f x) (f y) ∈ rareDistances (A.image f)) :
    dist x y ∈ rareDistances A := by
  classical
  obtain ⟨_,_,cap⟩ := mem_filter.mp h
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = dist x y)
  let F := (A.image f).offDiag.filter (fun p => dist p.1 p.2 = dist (f x) (f y))
  have bound : E.card ≤ F.card := by
    apply card_le_card_of_injOn (fun p : Plane × Plane => (f p.1,f p.2))
    · intro p hp
      obtain ⟨off,eq⟩ := mem_filter.mp hp
      obtain ⟨a,b,n⟩ := mem_offDiag.mp off
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b,
        fun e => n (inj a b e)⟩,copies _ a _ b _ hx _ hy eq⟩
    · intro p hp q hq eq
      obtain ⟨a,b,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
      obtain ⟨c,d,_⟩ := mem_offDiag.mp (mem_filter.mp hq).1
      exact Prod.ext (inj a c (congrArg Prod.fst eq)) (inj b d (congrArg Prod.snd eq))
  have realized : dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  refine mem_filter.mpr ⟨realized,CollinearRare.realized_pos realized,?_⟩
  change E.card/2 ≤ A.card
  change F.card/2 ≤ (A.image f).card at cap
  exact (Nat.div_le_div_right bound).trans (cap.trans card_image_le)

theorem few {A : Finset Plane} (f : Plane → Plane) (inj : Set.InjOn f A)
    (copies : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist x y = dist a b →
      dist (f x) (f y) = dist (f a) (f b))
    (small : (rareDistances A).card ≤ 1) :
    (rareDistances (A.image f)).card ≤ 1 := by
  classical
  have lift (d : ℝ) (hd : d ∈ rareDistances (A.image f)) :
      ∃ x ∈ A, ∃ y ∈ A, dist (f x) (f y) = d ∧ dist x y ∈ rareDistances A := by
    obtain ⟨⟨u,v⟩,off,eq⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp off
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ⟨x,hx,y,hy,eq,pull f inj copies hx hy (fun e => ne (congrArg f e)) (eq.symm ▸ hd)⟩
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨x,hx,y,hy,xy,rare₁⟩ := lift d hd
  obtain ⟨a,ha,b,hb,ab,rare₂⟩ := lift e he
  have same := card_le_one.mp small _ rare₁ _ rare₂
  exact xy.symm.trans ((copies x hx y hy a ha b hb same).trans ab)

#print axioms pull
#print axioms few

end Erdos132.CoarsenLengths
