import Mathlib

namespace Erdos132.CircleDifferences
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]

noncomputable def diffs (B : Finset G) : Finset G :=
  (B ×ˢ B).image (fun p => p.1 - p.2)

noncomputable def row (B : Finset G) (g : G) : Finset G :=
  B.filter (fun x => x + g ∈ B)

theorem row_le (B : Finset G) (g : G) : (row B g).card ≤ B.card :=
  card_le_card (filter_subset _ _)

private theorem difference_mem {B : Finset G} {a b : G} (ha : a ∈ B) (hb : b ∈ B) :
    a - b ∈ diffs B := mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩

theorem neg_mem {B : Finset G} {g : G} (hg : g ∈ diffs B) : -g ∈ diffs B := by
  obtain ⟨⟨a,b⟩, pair, rfl⟩ := mem_image.mp hg
  obtain ⟨ha,hb⟩ := mem_product.mp pair
  simpa using difference_mem hb ha

private theorem shifted_subset (B : Finset G) {b : G} (hb : b ∈ B) :
    B.image (fun x => x - b) ⊆ diffs B := by
  rintro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  exact difference_mem hx hb

private theorem shifted_card (B : Finset G) (b : G) :
    (B.image (fun x => x - b)).card = B.card := by
  apply card_image_of_injective
  intro x y h
  simpa using congrArg (fun q : G => q + b) h

/-- Each difference has a row of size at least 2|B|−|B−B|. -/
theorem row_lower (B : Finset G) {g : G} (hg : g ∈ diffs B) :
    2 * B.card ≤ (diffs B).card + (row B g).card := by
  classical
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp hg
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  let U := B.image (fun x => x - b)
  let V := B.image (fun x => x - a)
  have ucard : U.card = B.card := shifted_card B b
  have vcard : V.card = B.card := shifted_card B a
  have unionCap : (U ∪ V).card ≤ (diffs B).card :=
    card_le_card (union_subset (shifted_subset B hb) (shifted_subset B ha))
  have inside : (U ∩ V).image (fun q => q + b) ⊆ row B (a-b) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨qu,qv⟩ := mem_inter.mp hq
    obtain ⟨x,hx,hxq⟩ := mem_image.mp qu
    obtain ⟨y,hy,hyq⟩ := mem_image.mp qv
    have start : q + b = x := by rw [← hxq]; simp
    have stop : q + b + (a-b) = y := calc
      _ = q + a := by abel
      _ = y := by rw [← hyq]; simp
    exact mem_filter.mpr ⟨start.symm ▸ hx, stop.symm ▸ hy⟩
  have injective : Function.Injective (fun q : G => q + b) := fun _ _ h => add_right_cancel h
  have interCap := card_le_card inside
  rw [card_image_of_injective _ injective] at interCap
  have eq := card_union_add_card_inter U V
  omega

theorem add_mem_of_small (B : Finset G) (small : 2 * (diffs B).card < 3 * B.card)
    {g h : G} (hg : g ∈ diffs B) (hh : h ∈ diffs B) : g + h ∈ diffs B := by
  classical
  let U := row B g
  let V := row B (-h)
  have one : 2 * B.card ≤ (diffs B).card + U.card := row_lower B hg
  have two : 2 * B.card ≤ (diffs B).card + V.card := row_lower B (neg_mem hh)
  have cap : (U ∪ V).card ≤ B.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have eq := card_union_add_card_inter U V
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (U ∩ V).card)
  obtain ⟨u,v⟩ := mem_inter.mp hx
  have high : x+g ∈ B := (mem_filter.mp u).2
  have low : x+(-h) ∈ B := (mem_filter.mp v).2
  have found := difference_mem high low
  have id : x+g - (x+(-h)) = g+h := by abel
  exact id ▸ found

/-- The finite difference set is an actual finite subgroup below doubling 3/2. -/
theorem subgroup_of_small (B : Finset G) (small : 2 * (diffs B).card < 3 * B.card) :
    ∃ H : AddSubgroup G, (H : Set G) = (↑(diffs B) : Set G) := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < B.card)
  refine ⟨{ carrier := (↑(diffs B) : Set G)
            zero_mem' := ?_
            add_mem' := fun hg hh => add_mem_of_small B small hg hh
            neg_mem' := fun hg => neg_mem hg }, rfl⟩
  simpa using difference_mem hx hx

private theorem fibre (B : Finset G) (g : G) :
    ((B ×ˢ B).filter (fun p => p.1-p.2=g)).card = (row B g).card := by
  classical
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨pair,e⟩ := mem_filter.mp hp
    obtain ⟨u,v⟩ := mem_product.mp pair
    have move : p.2 + g = p.1 := by rw [← e]; abel
    exact mem_filter.mpr ⟨v, move.symm ▸ u⟩
  · intro p hp q hq h
    obtain ⟨_,ep⟩ := mem_filter.mp hp
    obtain ⟨_,eq⟩ := mem_filter.mp hq
    refine Prod.ext ?_ h
    calc
      p.1 = (p.1-p.2)+p.2 := (sub_add_cancel _ _).symm
      _ = (q.1-q.2)+q.2 := by rw [ep,eq,h]
      _ = q.1 := sub_add_cancel _ _
  · intro x hx
    obtain ⟨one,two⟩ := mem_filter.mp hx
    refine ⟨(x+g,x), mem_filter.mpr ⟨mem_product.mpr ⟨two,one⟩, ?_⟩, rfl⟩
    change x+g-x=g
    abel

theorem row_mass (B : Finset G) : ∑ g ∈ diffs B, (row B g).card = B.card ^ 2 := by
  classical
  calc
    _ = ∑g ∈ diffs B, ((B ×ˢ B).filter (fun p => p.1-p.2=g)).card :=
      sum_congr rfl (fun g _ => (fibre B g).symm)
    _ = (B ×ˢ B).card :=
      (card_eq_sum_card_fiberwise (s := B ×ˢ B) (t := diffs B)
        (f := fun p => p.1-p.2) (fun p hp => mem_image_of_mem _ hp)).symm
    _ = B.card ^ 2 := by simp [pow_two]

theorem deficit_mass (B : Finset G) :
    (∑g ∈ diffs B, (B.card - (row B g).card)) + B.card^2 =
      (diffs B).card * B.card := by
  classical
  rw [← row_mass B, ← sum_add_distrib]
  calc
    _ = ∑_g ∈ diffs B, B.card :=
      sum_congr rfl (fun g _ => Nat.sub_add_cancel (row_le B g))
    _ = _ := by simp

end Erdos132.CircleDifferences
#print axioms Erdos132.CircleDifferences.row_lower
#print axioms Erdos132.CircleDifferences.subgroup_of_small
#print axioms Erdos132.CircleDifferences.row_mass
#print axioms Erdos132.CircleDifferences.deficit_mass
