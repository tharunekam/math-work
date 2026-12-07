import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-! Cardinal bounds for constructing an independent set at a singular cardinal. -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u

/-- A cofinal list of smaller cardinals indexed by the cofinality of the initial ordinal. -/
theorem cofinal_cardinal_layers (c : Cardinal.{u}) :
    ∃ d : c.ord.cof.ord.ToType → Cardinal.{u}, (∀ i, d i < c) ∧
      ∀ t < c, ∃ i, t ≤ d i := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := c.ord) rfl
  let d (i : c.ord.cof.ord.ToType) := (f i.toOrd).val.card
  refine ⟨d, fun i => Cardinal.lt_ord.mp (f i.toOrd).property, ?_⟩
  intro t ht
  let a : Set.Iio c.ord := ⟨t.ord, Cardinal.ord_lt_ord.mpr ht⟩
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := hf.isCofinal_range a
  refine ⟨Ordinal.ToType.mk j, ?_⟩
  have hcard : t.ord.card ≤ (f j).val.card := Ordinal.card_le_card h
  simpa [d, Ordinal.ToType.toOrd] using hcard

/-- A union of fewer than the cofinality many small sets is still small,
including at singular cardinals. -/
theorem union_below_cofinality {V I : Type u} (c : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (width : #I < c.ord.cof) (sets : I → Set V) (small : ∀ i, #(sets i) < c) :
    #(⋃ i, sets i) < c :=
  (Cardinal.mk_iUnion_le sets).trans_lt
    (Cardinal.mul_lt_of_lt inf (width.trans_le (Ordinal.cof_ord_le c))
      (Cardinal.iSup_lt_of_lt_cof_ord width small))

/-- Deleting fewer than c vertices leaves c vertices in an initially large set. -/
theorem large_after_deletion {V : Type u} (c : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (A U : Set V) (large : c ≤ #A) (small : #U < c) : c ≤ #(A \ U : Set V) := by
  by_contra! h
  exact (Cardinal.add_lt_of_lt inf h small).not_ge
    (large.trans (Cardinal.le_mk_sdiff_add_mk A U))

/-- If a large set is a union of fewer than c bounded-degree layers, some
layer has cardinality at least any prescribed smaller cardinal. -/
theorem large_layer_of_cover {V I : Type u} (c t : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (width : #I < c) (target : t < c) (A : Set V) (large : c ≤ #A)
    (parts : I → Set V) (cover : A ⊆ ⋃ i, parts i) : ∃ i, t ≤ #(parts i) := by
  by_contra! none
  have sup_bound : (⨆ i, #(parts i)) ≤ t := ciSup_le' (fun i => (none i).le)
  exact ((Cardinal.mk_iUnion_le parts).trans_lt
    (Cardinal.mul_lt_of_lt inf width (sup_bound.trans_lt target))).not_ge
    (large.trans (Cardinal.mk_le_mk_of_subset cover))

/-- At singular c, any c-sized family of points of individual degree below c
has a uniformly degree-bounded subfamily of any prescribed smaller size. -/
theorem bounded_degree_layer {V : Type u} (c t : Cardinal.{u}) (hc : c.IsSingular)
    (target : t < c) (A : Set V) (large : c ≤ #A) (degree : V → Cardinal.{u})
    (thin : ∀ x ∈ A, degree x < c) :
    ∃ (D : Cardinal.{u}) (B : Set V), D < c ∧ B ⊆ A ∧ t ≤ #B ∧ ∀ x ∈ B, degree x ≤ D := by
  obtain ⟨d, small, cofinal⟩ := cofinal_cardinal_layers c
  let parts (i : c.ord.cof.ord.ToType) : Set V := {x | x ∈ A ∧ degree x ≤ d i}
  have width : #c.ord.cof.ord.ToType < c := by simpa using hc.cof_ord_lt
  have cover : A ⊆ ⋃ i, parts i := by
    intro x hx
    obtain ⟨i, hi⟩ := cofinal (degree x) (thin x hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  obtain ⟨i, hi⟩ := large_layer_of_cover c t hc.aleph0_le width target A large parts cover
  exact ⟨d i, parts i, small i, fun _ h => h.1, hi, fun _ h => h.2⟩

end OrdinalRay

#print axioms OrdinalRay.cofinal_cardinal_layers
#print axioms OrdinalRay.union_below_cofinality
#print axioms OrdinalRay.large_after_deletion
#print axioms OrdinalRay.large_layer_of_cover
#print axioms OrdinalRay.bounded_degree_layer
