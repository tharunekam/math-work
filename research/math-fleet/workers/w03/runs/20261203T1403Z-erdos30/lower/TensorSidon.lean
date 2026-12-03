import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-!
# A restriction on tensor constructions of Sidon sets

This file uses the pinned upstream `IsSidon` definition. It proves a construction
barrier, not either asymptotic half of Erdős problem 30.

For a Sidon set with at most one tagged point over each cell of a product, the
tag differences on the common columns of two distinct rows are injective.
Consequently a full product needs at least as many tag values as either factor.
For untagged subsets of products of Sidon sets, the exact obstruction is a
complete rectangle.
-/

namespace TensorSidon

open scoped Pointwise

variable {G K H : Type*}

/-- Occupied cells, each carrying one tag. -/
def taggedSet (E : Set (G × K)) (tag : G → K → H) : Set (G × K × H) :=
  (fun p : G × K => (p.1, p.2, tag p.1 p.2)) '' E

theorem mem_taggedSet (E : Set (G × K)) (tag : G → K → H)
    {x : G} {y : K} (h : (x, y) ∈ E) :
    (x, y, tag x y) ∈ taggedSet E tag :=
  ⟨(x, y), h, rfl⟩

section Tagged

variable [AddCommMonoid G] [AddCommMonoid K] [AddCommGroup H]

/-- Distinct rows have distinct tag differences on their common columns.
No Sidon hypotheses on the coordinate sets are needed. -/
theorem tag_difference_injOn_common_columns
    {E : Set (G × K)} {tag : G → K → H}
    (hS : IsSidon (taggedSet E tag)) {x x' : G} (hxx' : x ≠ x') :
    Set.InjOn (fun y => tag x y - tag x' y)
      {y | (x, y) ∈ E ∧ (x', y) ∈ E} := by
  intro y hy z hz heq
  have htag : tag x y + tag x' z = tag x' y + tag x z := by
    exact (sub_eq_sub_iff_add_eq_add.mp heq).trans (add_comm _ _)
  have hsum : (x, y, tag x y) + (x', z, tag x' z) =
      (x', y, tag x' y) + (x, z, tag x z) := by
    apply Prod.ext
    · exact add_comm x x'
    · apply Prod.ext
      · rfl
      · exact htag
  rcases hS _ (mem_taggedSet E tag hy.1) _ (mem_taggedSet E tag hy.2)
      _ (mem_taggedSet E tag hz.2) _ (mem_taggedSet E tag hz.1) hsum with h | h
  · exact (hxx' (congrArg Prod.fst h.1)).elim
  · exact congrArg (fun p : G × K × H => p.2.1) h.1

/-- The transposed tag-difference injection. -/
theorem tag_difference_injOn_common_rows
    {E : Set (G × K)} {tag : G → K → H}
    (hS : IsSidon (taggedSet E tag)) {y y' : K} (hyy' : y ≠ y') :
    Set.InjOn (fun x => tag x y - tag x y')
      {x | (x, y) ∈ E ∧ (x, y') ∈ E} := by
  intro x hx z hz heq
  have htag : tag x y + tag z y' = tag x y' + tag z y := by
    exact (sub_eq_sub_iff_add_eq_add.mp heq).trans (add_comm _ _)
  have hsum : (x, y, tag x y) + (z, y', tag z y') =
      (x, y', tag x y') + (z, y, tag z y) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact add_comm y y'
      · exact htag
  rcases hS _ (mem_taggedSet E tag hx.1) _ (mem_taggedSet E tag hx.2)
      _ (mem_taggedSet E tag hz.2) _ (mem_taggedSet E tag hz.1) hsum with h | h
  · exact (hyy' (congrArg (fun p : G × K × H => p.2.1) h.1)).elim
  · exact congrArg Prod.fst h.1

/-- A finite collection of common columns has size at most the tag group. -/
theorem common_columns_card_le [Fintype H]
    {E : Set (G × K)} {tag : G → K → H}
    (hS : IsSidon (taggedSet E tag)) {x x' : G} (hxx' : x ≠ x')
    (B : Finset K) [DecidablePred (fun y => (x, y) ∈ E ∧ (x', y) ∈ E)] :
    (B.filter fun y => (x, y) ∈ E ∧ (x', y) ∈ E).card ≤ Fintype.card H := by
  classical
  let C := B.filter fun y => (x, y) ∈ E ∧ (x', y) ∈ E
  let f : {y // y ∈ C} → H := fun y => tag x y - tag x' y
  have hf : Function.Injective f := by
    intro y z heq
    apply Subtype.ext
    exact tag_difference_injOn_common_columns hS hxx'
      (Finset.mem_filter.mp y.property).2
      (Finset.mem_filter.mp z.property).2 heq
  simpa [C] using Fintype.card_le_of_injective f hf

/-- A full finite rectangle inside the coordinate groups needs at least as
many tags as columns, provided it has two distinct rows. -/
theorem finite_grid_columns_le_tags [Fintype H]
    (A : Finset G) (B : Finset K) {tag : G → K → H}
    (hS : IsSidon (taggedSet ((A : Set G) ×ˢ (B : Set K)) tag))
    {x x' : G} (hx : x ∈ A) (hx' : x' ∈ A) (hxx' : x ≠ x') :
    B.card ≤ Fintype.card H := by
  classical
  let f : {y // y ∈ B} → H := fun y => tag x y - tag x' y
  have hf : Function.Injective f := by
    intro y z heq
    apply Subtype.ext
    exact tag_difference_injOn_common_columns hS hxx'
      ⟨⟨hx, y.property⟩, ⟨hx', y.property⟩⟩
      ⟨⟨hx, z.property⟩, ⟨hx', z.property⟩⟩ heq
  simpa using Fintype.card_le_of_injective f hf

/-- The transposed finite-grid cardinality bound. -/
theorem finite_grid_rows_le_tags [Fintype H]
    (A : Finset G) (B : Finset K) {tag : G → K → H}
    (hS : IsSidon (taggedSet ((A : Set G) ×ˢ (B : Set K)) tag))
    {y y' : K} (hy : y ∈ B) (hy' : y' ∈ B) (hyy' : y ≠ y') :
    A.card ≤ Fintype.card H := by
  classical
  let f : {x // x ∈ A} → H := fun x => tag x y - tag x y'
  have hf : Function.Injective f := by
    intro x z heq
    apply Subtype.ext
    exact tag_difference_injOn_common_rows hS hyy'
      ⟨⟨x.property, hy⟩, ⟨x.property, hy'⟩⟩
      ⟨⟨z.property, hy⟩, ⟨z.property, hy'⟩⟩ heq
  simpa using Fintype.card_le_of_injective f hf

/-- A full finite product with two nontrivial factors needs a tag group at
least as large as its larger factor. -/
theorem finite_grid_max_card_le_tags [Fintype H]
    (A : Finset G) (B : Finset K) {tag : G → K → H}
    (hS : IsSidon (taggedSet ((A : Set G) ×ˢ (B : Set K)) tag))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    max A.card B.card ≤ Fintype.card H := by
  obtain ⟨x, hx, x', hx', hxx'⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨y, hy, y', hy', hyy'⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  exact max_le (finite_grid_rows_le_tags A B hS hy hy' hyy')
    (finite_grid_columns_le_tags A B hS hx hx' hxx')

/-- On a full grid, two distinct rows force at least as many tags as columns. -/
theorem full_grid_columns_le_tags [Fintype K] [Fintype H]
    {tag : G → K → H} (hS : IsSidon (taggedSet Set.univ tag))
    {x x' : G} (hxx' : x ≠ x') :
    Fintype.card K ≤ Fintype.card H := by
  apply Fintype.card_le_of_injective (fun y => tag x y - tag x' y)
  intro y z heq
  exact tag_difference_injOn_common_columns hS hxx'
    ⟨Set.mem_univ _, Set.mem_univ _⟩
    ⟨Set.mem_univ _, Set.mem_univ _⟩ heq

/-- On a full grid, two distinct columns force at least as many tags as rows. -/
theorem full_grid_rows_le_tags [Fintype G] [Fintype H]
    {tag : G → K → H} (hS : IsSidon (taggedSet Set.univ tag))
    {y y' : K} (hyy' : y ≠ y') :
    Fintype.card G ≤ Fintype.card H := by
  apply Fintype.card_le_of_injective (fun x => tag x y - tag x y')
  intro x z heq
  exact tag_difference_injOn_common_rows hS hyy'
    ⟨Set.mem_univ _, Set.mem_univ _⟩
    ⟨Set.mem_univ _, Set.mem_univ _⟩ heq

/-- A full product with two nontrivial factors needs a tag group at least as
large as the larger factor. -/
theorem full_grid_max_card_le_tags [Fintype G] [Fintype K] [Fintype H]
    [Nontrivial G] [Nontrivial K]
    {tag : G → K → H} (hS : IsSidon (taggedSet Set.univ tag)) :
    max (Fintype.card G) (Fintype.card K) ≤ Fintype.card H := by
  obtain ⟨x, x', hxx'⟩ := exists_pair_ne G
  obtain ⟨y, y', hyy'⟩ := exists_pair_ne K
  exact max_le (full_grid_rows_le_tags hS hyy') (full_grid_columns_le_tags hS hxx')

end Tagged

/-- Every complete rectangle has a repeated row or column. -/
def RectangleFree (E : Set (G × K)) : Prop :=
  ∀ x x' y y', (x, y) ∈ E → (x, y') ∈ E →
    (x', y) ∈ E → (x', y') ∈ E → x = x' ∨ y = y'

section Untagged

variable [AddCommMonoid G] [AddCommMonoid K]

theorem rectangleFree_of_isSidon {E : Set (G × K)} (hS : IsSidon E) :
    RectangleFree E := by
  intro x x' y y' hxy hxy' hx'y hx'y'
  have hsum : (x, y) + (x', y') = (x, y') + (x', y) := by
    apply Prod.ext
    · rfl
    · exact add_comm y y'
  rcases hS _ hxy _ hxy' _ hx'y' _ hx'y hsum with h | h
  · exact Or.inr (congrArg Prod.snd h.1)
  · exact Or.inl (congrArg Prod.fst h.1)

/-- For a subset of a product of Sidon sets, rectangles are the only possible
new collisions. -/
theorem isSidon_iff_rectangleFree
    {A : Set G} {B : Set K} {E : Set (G × K)}
    (hA : IsSidon A) (hB : IsSidon B) (hE : E ⊆ A ×ˢ B) :
    IsSidon E ↔ RectangleFree E := by
  refine ⟨rectangleFree_of_isSidon, ?_⟩
  intro hrect
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd ⟨e, f⟩ hef ⟨g, h⟩ hgh heq
  have hx : a + e = c + g := congrArg Prod.fst heq
  have hy : b + f = d + h := congrArg Prod.snd heq
  rcases hA a (hE hab).1 c (hE hcd).1 e (hE hef).1 g (hE hgh).1 hx with
    ⟨hac, heg⟩ | ⟨hag, hec⟩
  · rcases hB b (hE hab).2 d (hE hcd).2 f (hE hef).2 h (hE hgh).2 hy with
      ⟨hbd, hfh⟩ | ⟨hbh, hfd⟩
    · exact Or.inl ⟨Prod.ext hac hbd, Prod.ext heg hfh⟩
    · have had : (a, d) ∈ E := by simpa only [hac] using hcd
      have heb : (e, b) ∈ E := by simpa only [heg, hbh] using hgh
      have hed : (e, d) ∈ E := by simpa only [hfd] using hef
      rcases hrect a e b d hab had heb hed with hae | hbd
      · exact Or.inr ⟨Prod.ext (hae.trans heg) hbh,
          Prod.ext (hae.symm.trans hac) hfd⟩
      · exact Or.inl ⟨Prod.ext hac hbd,
          Prod.ext heg (hfd.trans (hbd.symm.trans hbh))⟩
  · rcases hB b (hE hab).2 d (hE hcd).2 f (hE hef).2 h (hE hgh).2 hy with
      ⟨hbd, hfh⟩ | ⟨hbh, hfd⟩
    · have haf : (a, f) ∈ E := by simpa only [hag, hfh] using hgh
      have heb : (e, b) ∈ E := by simpa only [hec, hbd] using hcd
      rcases hrect a e b f hab haf heb hef with hae | hbf
      · exact Or.inl ⟨Prod.ext (hae.trans hec) hbd,
          Prod.ext (hae.symm.trans hag) hfh⟩
      · exact Or.inr ⟨Prod.ext hag (hbf.trans hfh),
          Prod.ext hec (hbf.symm.trans hbd)⟩
    · exact Or.inr ⟨Prod.ext hag hbh, Prod.ext hec hfd⟩

end Untagged

end TensorSidon
