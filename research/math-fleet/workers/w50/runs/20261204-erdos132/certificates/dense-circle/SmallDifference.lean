import Mathlib

namespace Erdos132.SmallDifference

open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def diffs (B C : Finset G) : Finset G :=
  (B ×ˢ C).image (fun q => q.1-q.2)

theorem mem_diffs {B C : Finset G} {g : G} :
    g ∈ diffs B C ↔ ∃ b ∈ B, ∃ c ∈ C, b-c=g := by
  constructor
  · intro h
    obtain ⟨⟨b,c⟩,mem,e⟩ := mem_image.mp h
    exact ⟨b,(mem_product.mp mem).1,c,(mem_product.mp mem).2,e⟩
  · rintro ⟨b,hb,c,hc,e⟩
    exact mem_image.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,e⟩

def shift (B : Finset G) (c : G) : Finset G := B.image (fun x => x-c)

theorem card_shift (B : Finset G) (c : G) : (shift B c).card = B.card := by
  unfold shift
  apply card_image_of_injective
  intro x y h
  simpa using h

theorem shift_subset {B C : Finset G} {c : G} (hc : c ∈ C) :
    shift B c ⊆ diffs B C := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  exact mem_diffs.mpr ⟨x,hx,c,hc,rfl⟩

def witnesses (B : Finset G) (d : G) : Finset G := B.filter (fun x => x-d ∈ B)

/-- Each difference is realized by two translated copies meeting in more than half of B. -/
theorem half_witnesses {B : Finset G} (small : 2*(diffs B B).card < 3*B.card)
    {d : G} (hd : d ∈ diffs B B) : B.card < 2*(witnesses B d).card := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_diffs.mp hd
  have U := card_le_card (union_subset (shift_subset ha) (shift_subset hb) :
    shift B a ∪ shift B b ⊆ diffs B B)
  have count := card_union_add_card_inter (shift B a) (shift B b)
  rw [card_shift,card_shift] at count
  have I : (shift B a ∩ shift B b).card ≤ (witnesses B (a-b)).card := by
    apply card_le_card_of_injOn (fun z : G => z+a)
    · intro z hz
      obtain ⟨za,zaB,zaeq⟩ := mem_image.mp (mem_inter.mp hz).1
      obtain ⟨zb,zbB,zbeq⟩ := mem_image.mp (mem_inter.mp hz).2
      apply mem_filter.mpr
      constructor
      · simpa [←zaeq] using zaB
      · have eq : (z+a)-(a-b)=zb := by rw [←zbeq]; abel
        simpa only [eq] using zbB
    · intro x hx y hy eq
      exact add_right_cancel eq
  omega

theorem neg_difference {B : Finset G} {d : G} (hd : d ∈ diffs B B) :
    -d ∈ diffs B B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_diffs.mp hd
  exact mem_diffs.mpr ⟨b,hb,a,ha,by abel⟩

theorem closed_add {B : Finset G} (small : 2*(diffs B B).card < 3*B.card)
    {d e : G} (hd : d ∈ diffs B B) (he : e ∈ diffs B B) : d+e ∈ diffs B B := by
  have h1 := half_witnesses small hd
  have h2 := half_witnesses small (neg_difference he)
  have u := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    witnesses B d ∪ witnesses B (-e) ⊆ B)
  have c := card_union_add_card_inter (witnesses B d) (witnesses B (-e))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (witnesses B d ∩ witnesses B (-e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diffs.mpr ⟨x-(-e),b,x-d,a,by abel⟩

def subgroup (B : Finset G) (nonempty : B.Nonempty)
    (small : 2*(diffs B B).card < 3*B.card) : AddSubgroup G where
  carrier := (diffs B B : Set G)
  zero_mem' := by
    obtain ⟨b,hb⟩ := nonempty
    exact mem_diffs.mpr ⟨b,hb,b,hb,sub_self _⟩
  add_mem' := fun hx hy => closed_add small hx hy
  neg_mem' := fun hx => neg_difference hx

/-- A cross spectrum below two complete translates forces all relative phases into H. -/
theorem cross_differences_subset (B C : Finset G) (H : AddSubgroup G)
    (inside : ∀ d ∈ diffs B B, d ∈ H) (cap : (diffs B C).card < 2*B.card) :
    ∀ d ∈ diffs C C, d ∈ H := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_diffs.mp hd
  have u := card_le_card (union_subset (shift_subset ha) (shift_subset hb) :
    shift B a ∪ shift B b ⊆ diffs B C)
  have count := card_union_add_card_inter (shift B a) (shift B b)
  rw [card_shift,card_shift] at count
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(shift B a ∩ shift B b).card by omega)
  obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_inter.mp hz).1
  obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_inter.mp hz).2
  apply inside
  apply mem_diffs.mpr
  refine ⟨x,hx,y,hy,?_⟩
  calc
    x-y = (x-a)-(y-b)+(a-b) := by abel
    _ = a-b := by rw [ex,ey]; simp

#print axioms Erdos132.SmallDifference.half_witnesses
#print axioms Erdos132.SmallDifference.closed_add
#print axioms Erdos132.SmallDifference.cross_differences_subset
end Erdos132.SmallDifference
