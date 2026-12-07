import Mathlib

namespace OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1
open Finset
open scoped Classical
def H1 : Prop := ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∃ C : ℕ,
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤ r*m + (Ioc (r*m) ((r+1)*m) ∩ A).card + C
end OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1


/-! A weighted upper-half bound for the general Erdős 13 admissibility condition.
The least-element residue method follows Yi Yu's interval estimates
(Zenodo record 24752966). We count the terminal block separately.
The adapted Kneser formalization and its authors are identified below.
Credit: @tharunekam
-/
/- Adapted from MiscYD/AddCombi/Kneser/MulStab.lean and Kneser.lean in
YaelDillies/misc-yd at 8bf8e09 (Lean 4.33.0). The original Apache-2.0
license applies. This adaptation keeps the multiplicative proof, expands the
two quotient-image notations and uses the existing type synonym for addition. -/
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/

section

open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}


section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}


instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/

def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩


lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _


lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]


lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]


lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]


lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]


lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

 protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab


lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]


lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab


lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]


lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]


lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2


lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]


lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}


lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha


lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]


lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset


lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]


lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]


lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]


lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in

lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ (stabilizer α (s : Set α))) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]


lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h


lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb


lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _


lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s


lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStab`. -/

private abbrev fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩


lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #((Finset.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp


lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #(((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))) =
      ((s * t).mulStab ×
        ↥(((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) *
        ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]


end Finset
end

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/

section

open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/-! ### Auxiliary results -/


lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst


lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose! hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)


lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]


lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose! has
  exact subset_trans has hst


lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose! hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd


lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd


private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

private theorem measureInduction {P : ℕ → Prop} (n : ℕ)
    (step : ∀ i, (∀ j < i, P j) → P i) : P n := Nat.strong_induction_on n step

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using measureInduction generalizing α with | step n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStab) = #(s * t).mulStab * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

end Finset
end


namespace OMA

open scoped Pointwise

/-- The additive aperiodic two-set bound, obtained from the multiplicative
Kneser theorem through Mathlib's group type synonym. -/
theorem aperiodicTwoSetGrowth {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (s t : Finset Q) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : ∀ x : Q, x +ᵥ (s + t) = s + t → x = 0) :
    s.card + t.card ≤ (s + t).card + 1 := by
  let S : Finset (Multiplicative Q) := s
  let T : Finset (Multiplicative Q) := t
  have hS : S.Nonempty := hs
  have hT : T.Nonempty := ht
  have hOne : (S * T).mulStab = 1 := by
    ext x
    rw [Finset.mem_mulStab (hS.mul hT), Finset.mem_one]
    constructor
    · intro hx
      exact h x.toAdd hx
    · rintro rfl
      exact one_smul _ _
  have hKn := Finset.mul_kneser S T
  have k : S.card + T.card ≤ (S * T).card + 1 := by
    simpa only [hOne, mul_one, Finset.card_one] using hKn
  exact k

end OMA

open scoped Pointwise

namespace OMA

universe u

/-- Addition of a fixed remainder preserves a period, so an aperiodic r-fold sum
has aperiodic partial sums. The hypotheses refer only to finset translations. -/
private theorem partialSumAperiodic {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (C : Finset Q) {k r : ℕ} (hk : k ≤ r)
    (hr : ∀ x : Q, x +ᵥ (r • C) = r • C → x = 0) :
    ∀ x : Q, x +ᵥ (k • C) = k • C → x = 0 := by
  intro x hx
  apply hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_nsmul, ← Finset.singleton_add, ← add_assoc, Finset.singleton_add, hx]

/-- The finite Kneser growth bound iterated in an aperiodic quotient. -/
private theorem iteratedGrowth {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (grow : ∀ s t : Finset Q, s.Nonempty → t.Nonempty →
      (∀ x : Q, x +ᵥ (s + t) = s + t → x = 0) →
      s.card + t.card ≤ (s + t).card + 1)
    (C : Finset Q) (hn : C.Nonempty) (r : ℕ)
    (hap : ∀ x : Q, x +ᵥ (r • C) = r • C → x = 0) :
    r * C.card + 1 ≤ (r • C).card + r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have prev := ih (partialSumAperiodic C (Nat.le_succ k) hap)
    have hk : (k • C).Nonempty := by
      obtain ⟨c, hc⟩ := hn
      exact ⟨k • c, Finset.nsmul_mem_nsmul hc⟩
    have step := grow (k • C) C hk hn (by simpa only [succ_nsmul] using hap)
    rw [Nat.succ_mul, succ_nsmul]
    omega

/-- In the quotient by the period of rD, no element of D lies in the zero
class; r times the number of occupied classes is at most |Q|+r-2. -/
theorem rfoldQuotientCardOfGrowth {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) (r : ℕ) (hne : D.Nonempty)
    (h0 : 0 ∉ r • D)
    (grow : ∀ {Q : Type u} [AddCommGroup Q] [DecidableEq Q],
      ∀ s t : Finset Q, s.Nonempty → t.Nonempty →
      (∀ x : Q, x +ᵥ (s + t) = s + t → x = 0) →
      s.card + t.card ≤ (s + t).card + 1) :
    let H := AddAction.stabilizer G ((r • D : Finset G) : Set G)
    letI := Classical.decEq (G ⧸ H)
    let C := D.image (QuotientAddGroup.mk' H)
    0 ∉ C ∧ r * C.card + 2 ≤ Nat.card (G ⧸ H) + r := by
  classical
  let S := r • D
  let H := AddAction.stabilizer G (S : Set G)
  let Q := G ⧸ H
  letI : DecidableEq Q := Classical.decEq Q
  let π : G →+ Q := QuotientAddGroup.mk' H
  let C := D.image π
  change 0 ∉ C ∧ r * C.card + 2 ≤ Nat.card Q + r
  have he : S.image π = r • C := Finset.image_nsmul π D r
  have hz : (0 : Q) ∉ r • C := by
    rw [← he]
    rintro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    have hxH : x ∈ H := (QuotientAddGroup.eq_zero_iff x).mp hx0
    have hn := (AddAction.mem_stabilizer_set.mp (H.neg_mem hxH) x).2 hx
    exact h0 (by simpa [vadd_eq_add] using hn)
  have hs : AddAction.stabilizer Q ((r • C : Finset Q) : Set Q) = ⊥ := by
    rw [← he, Finset.coe_image]
    exact AddAction.stabilizer_image_coe_quotient (S : Set G)
  have hperiod : ∀ x : Q, x +ᵥ (r • C) = r • C → x = 0 := by
    intro x hx
    have hxmem : x ∈ AddAction.stabilizer Q (r • C) := hx
    rw [← AddAction.stabilizer_coe_finset, hs] at hxmem
    exact hxmem
  have hc := iteratedGrowth grow C (hne.image _) r hperiod
  letI : Fintype Q := Fintype.ofFinite Q
  have hlt : (r • C).card < Fintype.card Q := by
    apply Finset.card_lt_card
    apply lt_of_le_of_ne (Finset.subset_univ _)
    intro e
    exact hz (e ▸ Finset.mem_univ 0)
  constructor
  · intro hC
    apply hz
    simpa using (Finset.nsmul_mem_nsmul (n := r) hC)
  · rw [Nat.card_eq_fintype_card]
    omega

end OMA

namespace OMA

open scoped Pointwise

/-- A forbidden r-term divisible sum is exactly zero avoidance after reduction
modulo a. Repetitions are allowed, since the witnesses range over Fin r. -/
theorem avoidZeroMod {a r : ℕ} (D : Finset ℕ)
    (hf : ∀ f : Fin r → ℕ, (∀ i, f i ∈ D) → ¬ a ∣ ∑ i, f i) :
    0 ∉ r • D.image (Nat.castAddMonoidHom (ZMod a)) := by
  rw [← Finset.image_nsmul]
  intro h
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
  obtain ⟨f, he⟩ := Finset.mem_nsmul.mp hx
  have hsum : ∑ i, ((f i : D) : ℕ) = x := by
    simpa only [List.sum_ofFn] using he
  exact hf (fun i => f i) (fun i => (f i).property)
    (hsum.symm ▸ (ZMod.natCast_eq_zero_iff x a).mp hx0)

end OMA

namespace OMA.Erdos13Upper

open Finset

/-- Identify the index of a subgroup of a finite cyclic group with the order
of the image of one, and compare occupied classes with natural remainders. -/
theorem naturalIndex {a : ℕ} [NeZero a] (H : AddSubgroup (ZMod a)) (T : Finset ℕ) (r : ℕ) :
    letI := Classical.decEq (ZMod a ⧸ H)
    let P := (T.image (fun x : ℕ => (x : ZMod a))).image (QuotientAddGroup.mk' H)
    0 ∉ P → r * P.card + 2 ≤ Nat.card (ZMod a ⧸ H) + r →
    ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ a = q*h ∧
      (∀ x ∈ T, ¬q ∣ x) ∧ r*(T.image (fun x => x%q)).card ≤ q+r-2 := by
  classical
  let Q := ZMod a ⧸ H
  letI : DecidableEq Q := Classical.decEq Q
  let π : ZMod a →+ Q := QuotientAddGroup.mk' H
  let g := π 1
  let q := addOrderOf g
  let P := (T.image (fun x : ℕ => (x : ZMod a))).image π
  change 0 ∉ P → r*P.card+2 ≤ Nat.card Q+r → _
  intro avoid count
  have mult (n : ℕ) : n • g = π (n : ZMod a) := by
    change n • π (1 : ZMod a) = _
    rw [← map_nsmul]
    simp
  have card : q = Nat.card Q := by
    apply addOrderOf_eq_card_of_forall_mem_multiples
    intro z
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective H z
    exact ⟨u.val, (mult u.val).trans (congrArg π (ZMod.natCast_zmod_val u))⟩
  have qpos : 0 < q := card.trans_gt Nat.card_pos
  have div : q ∣ a := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mult, ZMod.natCast_self, map_zero]
  obtain ⟨h, period⟩ := div
  have hpos : 0 < h := by
    by_contra hz
    have he : h=0 := by omega
    exact NeZero.ne a (by simpa [he] using period)
  have inP {x : ℕ} (hx : x ∈ T) : π (x : ZMod a) ∈ P :=
    mem_image.mpr ⟨_, mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
  refine ⟨q,h,qpos,hpos,period,?_,?_⟩
  · intro x hx divides
    have hz : x • g = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).1 divides
    rw [mult] at hz
    exact avoid (hz ▸ inP hx)
  · let R := T.image (fun x => x%q)
    have maps : Set.MapsTo (fun k : ℕ => k • g) (R : Set ℕ) (P : Set Q) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      change (x % q) • g ∈ P
      rw [show (x%q) • g = x • g by exact mod_addOrderOf_nsmul g x, mult]
      exact inP hx
    have bound (k : ℕ) (hk : k ∈ R) : k < q := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hk
      exact Nat.mod_lt _ qpos
    have inj : Set.InjOn (fun k : ℕ => k • g) (R : Set ℕ) := by
      intro k hk l hl eq
      have eq' : k % q = l % q := nsmul_inj_mod.mp eq
      simpa [Nat.mod_eq_of_lt (bound k hk), Nat.mod_eq_of_lt (bound l hl)] using eq'
    have bound' := Nat.mul_le_mul_left r (Finset.card_le_card_of_injOn _ maps inj)
    change r*R.card ≤ _
    omega

end OMA.Erdos13Upper

open Finset

lemma card_le_residues_mul_ceiling (S : Finset ℕ) {a N q : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) :
    S.card ≤ (S.image (fun x => x % q)).card * ((N - a + (q - 1)) / q) := by
  classical
  let B := (N - a + (q - 1)) / q
  let f : ℕ → ℕ × ℕ := fun x => (x % q, (x - (a + 1)) / q)
  have maps : Set.MapsTo f (S : Set ℕ)
      (((S.image (fun x => x % q)).product (range B) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx
    change x ∈ S at hx
    obtain ⟨hax, hxN⟩ := mem_Ioc.mp (hs hx)
    apply mem_product.mpr
    refine ⟨mem_image.mpr ⟨x, hx, rfl⟩, mem_range.mpr ?_⟩
    change (x - (a + 1)) / q < (N - a + (q - 1)) / q
    have h := Nat.div_le_div_right (c := q) (show (x - (a + 1)) + q ≤ N - a + (q - 1) by omega)
    rwa [Nat.add_div_right _ hq] at h
  have injective : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp (hs hx)
    obtain ⟨hy₁, hy₂⟩ := mem_Ioc.mp (hs hy)
    have hr : x % q = y % q := congrArg Prod.fst heq
    have hd : (x - (a+1)) / q = (y - (a+1)) / q := congrArg Prod.snd heq
    have hm : Nat.ModEq q ((a+1)+(x-(a+1))) ((a+1)+(y-(a+1))) := by
      rw [show (a+1)+(x-(a+1))=x by omega, show (a+1)+(y-(a+1))=y by omega]
      exact hr
    have hh : (x - (a+1)) % q = (y - (a+1)) % q := Nat.ModEq.add_left_cancel' _ hm
    have hsum := Nat.mod_add_div (x-(a+1)) q
    rw [hh, hd, Nat.mod_add_div] at hsum
    omega
  simpa [B] using card_le_card_of_injOn f maps injective

lemma mul_card_le_residue_span (S : Finset ℕ) {a N q : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) :
    q * S.card ≤ (S.image (fun x => x % q)).card * (N - a + q) := by
  have hc := Nat.mul_le_mul_left q (card_le_residues_mul_ceiling S hq hs)
  have hb := Nat.mod_add_div (N-a+(q-1)) q
  have hB : q * ((N-a+(q-1))/q) ≤ N-a+q := by omega
  calc
    _ ≤ q * ((S.image (fun x => x % q)).card * ((N-a+(q-1))/q)) := hc
    _ = (S.image (fun x => x % q)).card * (q * ((N-a+(q-1))/q)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hB

lemma card_le_residue_mul_h (S : Finset ℕ) {a N q h : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) (hN : N < 2*a) (ha : a = q*h) :
    S.card ≤ (S.image (fun x => x % q)).card * h := by
  apply (card_le_residues_mul_ceiling S hq hs).trans
  apply Nat.mul_le_mul_left
  have hlt : (N-a+(q-1))/q < h+1 := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h q, ← ha]
    omega
  omega

namespace Erdos13UpperHalf

private theorem cancel_right_nat {x y k : Nat} (h : x*k ≤ y*k) (hk : 0 < k) : x ≤ y := by
  apply Nat.le_of_not_gt
  intro hgt
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hgt hk)

/-- A quotient and a stabilizer of large order cannot support a dense upper half. -/
theorem large_fiber_bound (r m a q h c s : Nat) (hr : 3 ≤ r) (hs : 0 < s)
    (half : (r+1)*m < 2*a) (a_le : a ≤ (r+1)*m) (period : a = q*h)
    (q_large : 100*r ≤ q) (h_large : 100*r ≤ h) (classes : r*c ≤ q+r-2)
    (fibers : q*(s-1) ≤ c*((r+1)*m-a+q)) :
    (r+1)*s ≤ r*m+(r+1) := by
  let n := (r+1)*m
  let t := s-1
  let l := n-a+q
  change q*t ≤ c*l at fibers
  change n < 2*a at half
  change a ≤ n at a_le
  have qpos : 0 < q := by omega
  have rpos : 0 < r := by omega
  have hc : 100*(r*c) ≤ 101*q := by omega
  have qn : 100*q ≤ n := calc
    100*q ≤ h*q := Nat.mul_le_mul_right q (by omega)
    _ = a := by rw [Nat.mul_comm, ← period]
    _ ≤ n := a_le
  have hl : 100*l ≤ 51*n := by dsimp [l]; omega
  have cross : (10000*(r*t))*q ≤ (5151*n)*q := calc
    (10000*(r*t))*q = (10000*r)*(q*t) := by ac_rfl
    _ ≤ (10000*r)*(c*l) := Nat.mul_le_mul_left _ fibers
    _ = (100*(r*c))*(100*l) := by change ((100*100)*r)*(c*l) = _; ac_rfl
    _ ≤ (101*q)*(51*n) := Nat.mul_le_mul hc hl
    _ = (5151*n)*q := by change _ = ((101*51)*n)*q; ac_rfl
  have hn := cancel_right_nat cross qpos
  have ht : 16*(r*t) ≤ 9*n := by omega
  have hratio : 3*(r+1) ≤ 4*r := by omega
  have hn' : 3*n ≤ 4*(r*m) := calc
    3*n = (3*(r+1))*m := by dsimp [n]; ac_rfl
    _ ≤ (4*r)*m := Nat.mul_le_mul_right m hratio
    _ = 4*(r*m) := by ac_rfl
  have ht' : (4*t)*r ≤ (3*m)*r := calc
    (4*t)*r = 4*(r*t) := by ac_rfl
    _ ≤ 3*(r*m) := by omega
    _ = (3*m)*r := by ac_rfl
  have scaled : 12*((r+1)*t) ≤ 12*(r*m) := calc
    12*((r+1)*t) = (3*(r+1))*(4*t) := by change (3*4)*((r+1)*t) = _; ac_rfl
    _ ≤ (4*r)*(3*m) := Nat.mul_le_mul hratio (cancel_right_nat ht' rpos)
    _ = 12*(r*m) := by change _ = (4*3)*(r*m); ac_rfl
  have tail : (r+1)*t ≤ r*m := by omega
  have s_eq : s = t+1 := by dsimp [t]; omega
  rw [s_eq, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right tail _

/-- The bounded stabilizer estimate consumes only an additive constant. -/
theorem small_fiber_bound (r m a h s top : Nat) (r_ge : 3 ≤ r) (s_pos : 0 < s)
    (h_small : h < 100*r) (a_le : a ≤ r*m) (top_le : top ≤ s)
    (count : r*(s-1) ≤ a+(r-2)*h) (outside : s-top ≤ r*m-a+1) :
    (r+1)*s ≤ r*m+top+(r+1)+(r-2)*(100*r) := by
  have loss := Nat.mul_le_mul_left (r-2) (Nat.le_of_lt h_small)
  have s_eq : s = (s-1)+1 := by omega
  have restore : r*s = r*(s-1)+r := calc
    r*s = r*((s-1)+1) := congrArg (r*·) s_eq
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Erdos13UpperHalf

namespace OMA.Erdos13Upper

open Finset

/-- Every element is compared only with elements strictly above it. -/
def Admissible (r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b : Fin r → ℕ, (∀ i, b i ∈ S) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i

private lemma adm_subset {r : ℕ} {S T : Finset ℕ} (h : Admissible r S)
    (sub : T ⊆ S) : Admissible r T :=
  fun a ha b hb hlt => h a (sub ha) b (fun i => sub (hb i)) hlt

/-- Potential used to pay once for each exceptional small modulus. -/
def moduli (r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (100*r)).filter (fun q => ∃ a ∈ S, q ∣ a)

private lemma moduli_drop {r a q : ℕ} {S : Finset ℕ} (ha : a ∈ S)
    (hq : q < 100*r) (hd : q ∣ a) (havoid : ∀ x ∈ S.erase a, ¬q ∣ x) :
    (moduli r (S.erase a)).card < (moduli r S).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨hb, x, hx, hdx⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hb, x, mem_of_mem_erase hx, hdx⟩
  · intro eq
    have hs : q ∈ moduli r S := mem_filter.mpr ⟨mem_range.mpr hq, a, ha, hd⟩
    rw [← eq] at hs
    obtain ⟨_, x, hx, hdx⟩ := mem_filter.mp hs
    exact havoid x hx hdx

/-- The least member is either dispensable at the cost of one modulus, or the
weighted estimate already holds for this suffix. -/
def SuffixStep (r m K : ℕ) : Prop :=
  ∀ (S : Finset ℕ), (∀ x ∈ S, (r+1)*m < 2*x ∧ x ≤ (r+1)*m) →
    Admissible r S → S.Nonempty →
    (r+1)*S.card ≤ r*m + (S.filter (r*m < ·)).card + K ∨
    ∃ a ∈ S, ∃ q < 100*r, q ∣ a ∧ ∀ x ∈ S.erase a, ¬q ∣ x

theorem descend {r m K : ℕ} (step : SuffixStep r m K) (S : Finset ℕ)
    (interval : ∀ x ∈ S, (r+1)*m < 2*x ∧ x ≤ (r+1)*m)
    (adm : Admissible r S) :
    (r+1)*S.card ≤ r*m + (S.filter (r*m < ·)).card + K + (r+1)*(moduli r S).card := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  · rcases step S interval adm hn with good | ⟨a, ha, q, hq, hd, hex⟩
    · omega
    · have sub := Finset.erase_subset a S
      have recur := ih (S.erase a) (Finset.erase_ssubset ha)
        (fun x hx => interval x (sub hx)) (adm_subset adm sub)
      have drop := moduli_drop ha hq hd hex
      have paid := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt drop)
      have top_bound : ((S.erase a).filter (r*m < ·)).card ≤ (S.filter (r*m < ·)).card :=
        Finset.card_le_card (fun x hx => mem_filter.mpr
          ⟨sub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
      have sc : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
      rw [sc, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_succ] at paid
      omega
  · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [h]

theorem upper_of_step {r : ℕ} (K : ℕ)
    (steps : ∀ m, SuffixStep r m K) :
    ∃ C : ℕ, ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → Admissible r A →
      (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
        r*m + (Ioc (r*m) ((r+1)*m) ∩ A).card + C := by
  classical
  refine ⟨K+(r+1)*(100*r), ?_⟩
  intro m A sub adm
  let S := A.filter (fun x => (r+1)*m < 2*x)
  have small : (moduli r S).card ≤ 100*r := by
    unfold moduli
    simpa only [Finset.card_range] using Finset.card_le_card (Finset.filter_subset _ (range (100*r)))
  have bound := descend (steps m) S
    (fun x hx => ⟨(mem_filter.mp hx).2, (mem_Icc.mp (sub (mem_filter.mp hx).1)).2⟩)
    (adm_subset adm (Finset.filter_subset _ _))
  have top : (S.filter (r*m < ·)).card ≤ (Ioc (r*m) ((r+1)*m) ∩ A).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hs, above⟩ := mem_filter.mp hx
    have ha := (mem_filter.mp hs).1
    exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨above, (mem_Icc.mp (sub ha)).2⟩, ha⟩
  have budget := Nat.mul_le_mul_left (r+1) small
  change (r+1)*S.card ≤ _
  omega

end OMA.Erdos13Upper

open Finset

namespace OMA.Erdos13Upper

/-- Convert a Kneser residue obstruction at the least point to a one-step estimate. -/
theorem suffix_of_residue (r m : ℕ) (r_ge : 3 ≤ r)
    (obstruct : ∀ (a : ℕ) (T : Finset ℕ), 0 < a → T.Nonempty →
      (∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬ a ∣ ∑ i, b i) →
      ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ a = q*h ∧
        (∀ x ∈ T, ¬ q ∣ x) ∧ r*(T.image (fun x => x%q)).card ≤ q+r-2) :
    SuffixStep r m ((r+1)+(r-2)*(100*r)) := by
  classical
  intro S interval adm ne
  let a := S.min' ne
  have ha : a ∈ S := S.min'_mem ne
  have least : ∀ x ∈ S, a ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨half, a_le⟩ := interval a ha
  have a_pos : 0 < a := by omega
  let T := S.erase a
  have t_card : T.card = S.card - 1 := Finset.card_erase_of_mem ha
  by_cases tne : T.Nonempty
  · have t_interval : T ⊆ Ioc a ((r+1)*m) := by
      intro x hx
      obtain ⟨hne, hs⟩ := mem_erase.mp hx
      exact mem_Ioc.mpr ⟨lt_of_le_of_ne (least x hs) (Ne.symm hne), (interval x hs).2⟩
    obtain ⟨q, h, qpos, _, period, avoids, classes⟩ := obstruct a T a_pos tne (by
      intro b hb
      apply adm a ha b
      · exact fun i => mem_of_mem_erase (hb i)
      · exact fun i => (mem_Ioc.mp (t_interval (hb i))).1)
    by_cases qsmall : q < 100*r
    · exact Or.inr ⟨a, ha, q, qsmall, ⟨h, period⟩, avoids⟩
    left
    have spos := Finset.card_pos.mpr ne
    by_cases tops : r*m < a
    · have all : ∀ x ∈ S, r*m < x := fun x hx => lt_of_lt_of_le tops (least x hx)
      have same : S.filter (r*m < ·) = S := Finset.filter_true_of_mem all
      have sub : S ⊆ Ioc (r*m) ((r+1)*m) := by
        intro x hx; exact mem_Ioc.mpr ⟨all x hx, (interval x hx).2⟩
      have card := Finset.card_le_card sub
      rw [Nat.card_Ioc, Nat.add_mul, Nat.one_mul] at card
      have bound := Nat.mul_le_mul_left r (show S.card ≤ m by omega)
      rw [same, Nat.add_mul, Nat.one_mul]
      omega
    by_cases hsmall : h < 100*r
    · have small := card_le_residue_mul_h T qpos t_interval half period
      have count : r*(S.card-1) ≤ a+(r-2)*h := calc
        _ = r*T.card := by rw [t_card]
        _ ≤ r*((T.image (fun x => x%q)).card*h) := Nat.mul_le_mul_left r small
        _ = (r*(T.image (fun x => x%q)).card)*h := by ac_rfl
        _ ≤ (q+r-2)*h := Nat.mul_le_mul_right h classes
        _ = _ := by rw [show q+r-2=q+(r-2) by omega, Nat.add_mul, ← period]
      have split := S.card_filter_add_card_filter_not (r*m < ·)
      have sub : S.filter (fun x => ¬r*m < x) ⊆ Icc a (r*m) := by
        intro x hx
        obtain ⟨hs, low⟩ := mem_filter.mp hx
        exact mem_Icc.mpr ⟨least x hs, Nat.le_of_not_gt low⟩
      have low := Finset.card_le_card sub
      rw [Nat.card_Icc] at low
      have bound := Erdos13UpperHalf.small_fiber_bound r m a h S.card
        (S.filter (r*m < ·)).card r_ge spos hsmall (by omega)
        (Finset.card_le_card (Finset.filter_subset _ _)) count (by omega)
      omega
    · have fibers := mul_card_le_residue_span T qpos t_interval
      rw [t_card] at fibers
      have bound := Erdos13UpperHalf.large_fiber_bound r m a q h
        (T.image (fun x => x%q)).card S.card r_ge spos half a_le period
        (by omega) (by omega) classes fibers
      omega
  · left
    have t_empty := Finset.not_nonempty_iff_eq_empty.mp tne
    rw [t_empty, Finset.card_empty] at t_card
    have spos := Finset.card_pos.mpr ne
    rw [show S.card = 1 by omega, Nat.mul_one]
    omega

end OMA.Erdos13Upper

open scoped Pointwise

/-- The upper-half estimate of the general Erdős 13 reduction. -/
theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1.H1 := by
  classical
  intro r hr _
  apply OMA.Erdos13Upper.upper_of_step ((r+1)+(r-2)*(100*r))
  intro m
  apply OMA.Erdos13Upper.suffix_of_residue r m hr
  intro a T ha hn free
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  let D := T.image (fun x : ℕ => (x : ZMod a))
  have hz : 0 ∉ r • D := OMA.avoidZeroMod T free
  have bound := OMA.rfoldQuotientCardOfGrowth D r (hn.image _) hz (@OMA.aperiodicTwoSetGrowth)
  let H := AddAction.stabilizer (ZMod a) ((r • D : Finset (ZMod a)) : Set (ZMod a))
  exact OMA.Erdos13Upper.naturalIndex H T r bound.1 bound.2





/-!
# Prime witnesses for the upper-half deletion argument

A deletion removes a multiple of `q` from one residue class modulo `L`.
The remaining points all occupy a single nonzero residue class modulo `q`.
-/

namespace OMA.Erdos13Upper.Sharp

open scoped BigOperators

/-- A newly acquired prime power contributes at least its base to the
integer factor by which the running least common multiple grows. -/
theorem prime_mul_dvd_lcm {p e L q : ℕ} (hp : p.Prime)
    (hd : p ^ e ∣ q) (hnew : ¬p ^ e ∣ L) :
    p * L ∣ Nat.lcm L q := by
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left L q
  have hpow : p ^ e ∣ L * k := by
    rw [← hk]
    exact hd.trans (Nat.dvd_lcm_right L q)
  have hpk : p ∣ k := by
    by_contra h
    have hc : Nat.Coprime (p ^ e) k := (hp.coprime_pow_of_not_dvd h).symm
    exact hnew (hc.dvd_of_dvd_mul_right hpow)
  obtain ⟨d, hd'⟩ := hpk
  refine ⟨d, ?_⟩
  rw [hk, hd']
  ac_rfl

/-- A nonzero residue of the survivors selects a prime power present in the
deleted modulus and missing from both the survivor and the previous lcm. -/
theorem deletion_prime {a b q L : ℕ} (hqa : q ∣ a)
    (previous : Nat.ModEq L a b) (hqb : ¬q ∣ b) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ (¬p ^ e ∣ b) ∧
      (¬p ^ e ∣ L) ∧ p * L ∣ Nat.lcm L q := by
  classical
  have exists_power : ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ ¬p ^ e ∣ b := by
    by_contra h
    apply hqb
    apply (Nat.dvd_iff_prime_pow_dvd_dvd b q).2
    intro p e hp hd
    by_contra hnb
    exact h ⟨p, e, hp, hd, hnb⟩
  obtain ⟨p, e, hp, hd, hnb⟩ := exists_power
  have hnew : ¬p ^ e ∣ L := by
    intro hL
    have hab : Nat.ModEq (p ^ e) a b := Nat.ModEq.of_dvd hL previous
    exact hnb (Nat.modEq_zero_iff_dvd.mp
      (hab.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hd.trans hqa))))
  exact ⟨p, e, hp, hd, hnb, hnew, prime_mul_dvd_lcm hp hd hnew⟩

/-- The chosen prime power misses every surviving point in the common residue. -/
theorem deletion_prime_for_tail {a q L : ℕ} (T : Finset ℕ) (hne : T.Nonempty)
    (hqa : q ∣ a) (previous : ∀ x ∈ T, Nat.ModEq L a x)
    (single : ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y) (avoids : ∀ x ∈ T, ¬q ∣ x) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ (¬p ^ e ∣ L) ∧
      (∀ x ∈ T, ¬p ^ e ∣ x) ∧ p * L ∣ Nat.lcm L q := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨p, e, hp, hd, hnb, hnew, gain⟩ :=
    deletion_prime hqa (previous b hb) (avoids b hb)
  refine ⟨p, e, hp, hd, hnew, ?_, gain⟩
  intro x hx hpx
  have hbx : Nat.ModEq (p ^ e) b x := Nat.ModEq.of_dvd hd (single b hb x hx)
  exact hnb (Nat.modEq_zero_iff_dvd.mp (hbx.trans (Nat.modEq_zero_iff_dvd.mpr hpx)))

/-- At any later deletion, the old prime power divides the running lcm and
misses the new pivot. A new prime-power witness must use a different prime. -/
theorem distinct_deletion_primes {p p' e f L a q : ℕ}
    (in_previous : p ^ e ∣ L) (misses_pivot : ¬p ^ e ∣ a)
    (divides_modulus : p' ^ f ∣ q) (modulus_dvd_pivot : q ∣ a)
    (new_power : ¬p' ^ f ∣ L) : p ≠ p' := by
  rintro rfl
  rcases le_total f e with h | h
  · exact new_power ((pow_dvd_pow _ h).trans in_previous)
  · exact misses_pivot ((pow_dvd_pow _ h).trans (divides_modulus.trans modulus_dvd_pivot))

/-- Multiplying the gains along a deletion sequence gives a divisor of the
terminal lcm; the initial lcm can be arbitrary. -/
theorem product_dvd_final (p L : ℕ → ℕ) (n : ℕ)
    (gain : ∀ i < n, p i * L i ∣ L (i+1)) :
    (∏ i ∈ Finset.range n, p i) * L 0 ∣ L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih (fun i hi => gain i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    refine Dvd.dvd.trans ?_ (gain n (Nat.lt_succ_self n))
    refine ⟨d, ?_⟩
    rw [Finset.prod_range_succ, hd]
    ac_rfl

end OMA.Erdos13Upper.Sharp

/-! Weighted residue-class rounding for the unrestricted arity companion to Erdős 13. -/

namespace Erdos13SharpWeights

/-- Two interval counts with the same residue bound can be combined before rounding.
Here `u` is the number of points above the minimum, and `v` counts those tail
points at most `r*m`. The interval lengths `b` and `d` exclude the minimum. -/
theorem weighted_tail_core {r m a q c u v b d : ℕ}
    (qpos : 0 < q) (half : (r+1)*m ≤ 2*a)
    (big_length : b+a = (r+1)*m) (low_length : d+a = r*m)
    (density : (r+2)*c ≤ 2*q)
    (large_count : q*u ≤ c*(b+q)) (low_count : q*v ≤ c*(d+q)) :
    r*u+v ≤ r*m+(r+1)*c := by
  have lengths : 2*(r*b+d) ≤ (r+2)*(r*m) := by
    have hhalf := Nat.mul_le_mul_left (r+1) half
    have hbig := congrArg (fun z : ℕ => r*z) big_length
    change r*(b+a) = r*((r+1)*m) at hbig
    nlinarith only [hhalf, hbig, low_length, Nat.zero_le m]
  have product_bound : c*(r*b+d) ≤ q*(r*m) := by
    have h₁ := Nat.mul_le_mul_left c lengths
    have h₂ := Nat.mul_le_mul_right (r*m) density
    nlinarith only [h₁, h₂]
  have total : q*(r*u+v) ≤ c*(r*b+d)+q*((r+1)*c) := by
    have h := Nat.mul_le_mul_left r large_count
    nlinarith only [h, low_count]
  have scaled : q*(r*u+v) ≤ q*(r*m+(r+1)*c) := calc
    _ ≤ c*(r*b+d)+q*((r+1)*c) := total
    _ ≤ q*(r*m)+q*((r+1)*c) := Nat.add_le_add_right product_bound _
    _ = _ := (Nat.mul_add _ _ _).symm
  apply Nat.le_of_not_gt
  intro contrary
  exact (Nat.not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_left contrary qpos)

/-- Weighted upper-half estimate with the minimum restored. The upper
tail and its nontop subinterval can both be bounded using the same `c` residues. -/
theorem weighted_suffix_bound {r m a q c s top : ℕ}
    (qpos : 0 < q) (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m)
    (top_lt : top < s) (density : (r+2)*c ≤ 2*q)
    (tail_count : q*(s-1) ≤ c*((r+1)*m-a+q))
    (low_count : q*(s-top-1) ≤ c*(r*m-a+q)) :
    (r+1)*s ≤ r*m+top+(r+1)*(c+1) := by
  have a_le : a ≤ (r+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have bound := weighted_tail_core qpos (Nat.le_of_lt half)
    (Nat.sub_add_cancel a_le) (Nat.sub_add_cancel minimum_le) density tail_count low_count
  have all_count : s-1+1 = s := by omega
  have nontop : (s-top-1)+1+top = s := by omega
  have restore := congrArg (fun z : ℕ => r*z) all_count
  change r*((s-1)+1) = r*s at restore
  nlinarith only [bound, nontop, restore]

/-- The residue bound from Kneser implies the required density throughout
the intermediate range, including its left endpoint `q = r+2`. -/
theorem middle_density {r q c : ℕ} (hr : 2 ≤ r) (lower : r+2 ≤ q)
    (kneser : r*c ≤ q+r-2) : (r+2)*c ≤ 2*q := by
  by_cases small : c ≤ 1
  · have bound := Nat.mul_le_mul_left (r+2) small
    rw [Nat.mul_one] at bound
    omega
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, r=u+2 := ⟨r-2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, c=v+2 := ⟨c-2, by omega⟩
    have k : (u+2)*(v+2)+2 ≤ q+(u+2) := by omega
    nlinarith only [k, Nat.zero_le (u*v)]

/-- For `r+2 ≤ q < 100*r` the rounding cost is at most `101*(r+1)`. -/
theorem middle_weight_bound {r m a q c s top : ℕ} (hr : 3 ≤ r)
    (lower : r+2 ≤ q) (upper : q < 100*r) (kneser : r*c ≤ q+r-2)
    (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m) (top_lt : top < s)
    (tail_count : q*(s-1) ≤ c*((r+1)*m-a+q))
    (low_count : q*(s-top-1) ≤ c*(r*m-a+q)) :
    (r+1)*s ≤ r*m+top+101*(r+1) := by
  have max_classes : c ≤ 100 := by
    apply Nat.le_of_not_gt
    intro large
    have h := Nat.mul_le_mul_left r (show 101 ≤ c by omega)
    rw [Nat.mul_comm r 101] at h
    omega
  have bound := weighted_suffix_bound (by omega : 0 < q) half minimum_le top_lt
    (middle_density (by omega) lower kneser) tail_count low_count
  have rounded := Nat.mul_le_mul_left (r+1) (show c+1 ≤ 101 by omega)
  rw [Nat.mul_comm (r+1) 101] at rounded
  omega

end Erdos13SharpWeights

namespace Erdos13UpperSharp

open Finset

/-- A distinct prime at every point blocks all repeated sums of larger points. -/
theorem admissible_of_residue_profiles {r : ℕ} {A : Finset ℕ}
    (profiles : ∀ a ∈ A, ∃ p : ℕ, p ∣ a ∧ ¬ p ∣ r ∧
      ∀ x ∈ A, a < x → (x : ZMod p) = 1) :
    ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) →
      (∀ i, a < b i) → ¬ a ∣ ∑ i, b i := by
  intro a ha b hmem hgt divides
  obtain ⟨p, hp, hpr, hone⟩ := profiles a ha
  have hz := (ZMod.natCast_eq_zero_iff (∑ i, b i) p).2 (dvd_trans hp divides)
  have he : ((∑ i, b i : ℕ) : ZMod p) = (r : ZMod p) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _ : Fin r, (1 : ZMod p) :=
        Finset.sum_congr rfl (fun i _ => hone (b i) (hmem i) (hgt i))
      _ = _ := by simp
  exact hpr ((ZMod.natCast_eq_zero_iff r p).1 (he.symm.trans hz))

def exampleSet : Finset ℕ := {440, 441, 445, 469, 649}

private theorem block_sum {p a : ℕ} (hp : p ∣ a) (b : Fin 649 → ℕ)
    (hc : ∀ i, (b i : ZMod p) = 649) (hn : (649 * 649 : ZMod p) ≠ 0) :
    ¬ a ∣ ∑ i, b i := by
  intro divides
  have hz : ((∑ i, b i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hp divides)
  have he : ((∑ i, b i : ℕ) : ZMod p) = 649 * 649 := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _ : Fin 649, (649 : ZMod p) := Finset.sum_congr rfl (fun i _ => hc i)
      _ = _ := by simp [nsmul_eq_mul]
  exact hn (he.symm.trans hz)

theorem example_admissible :
    ∀ a ∈ exampleSet, ∀ b : Fin 649 → ℕ, (∀ i, b i ∈ exampleSet) →
      (∀ i, a < b i) → ¬ a ∣ ∑ i, b i := by
  intro a ha b hmem hgt
  have step (p : ℕ) (hp : p ∣ a)
      (matchRes : ∀ x ∈ exampleSet, a < x → (x : ZMod p) = 649)
      (hn : (649 * 649 : ZMod p) ≠ 0) : ¬ a ∣ ∑ i, b i :=
    block_sum hp b (fun i => matchRes (b i) (hmem i) (hgt i)) hn
  simp only [exampleSet, mem_insert, mem_singleton] at ha
  rcases ha with ha | ha | ha | ha | ha <;> subst a
  all_goals first
    | apply step 2 (by decide) ?_ (by decide)
    | apply step 3 (by decide) ?_ (by decide)
    | apply step 5 (by decide) ?_ (by decide)
    | apply step 7 (by decide) ?_ (by decide)
    | intro _; have last := hgt 0; have member := hmem 0;
      simp only [exampleSet, mem_insert, mem_singleton] at member; omega
  all_goals
    intro x hx above
    simp only [exampleSet, mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx <;> subst x <;> first | omega | decide

theorem error_at_649 (C : ℕ)
    (bound : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (650*m) →
      (∀ a ∈ A, ∀ b : Fin 649 → ℕ, (∀ i, b i ∈ A) →
        (∀ i, a < b i) → ¬ a ∣ ∑ i, b i) →
      650*(A.filter (fun x => 650*m < 2*x)).card ≤
        649*m + (Ioc (649*m) (650*m) ∩ A).card + C) : 2601 ≤ C := by
  have sub : exampleSet ⊆ Icc 1 (650*1) := by
    intro a ha
    simp only [exampleSet, mem_insert, mem_singleton] at ha
    rcases ha with h | h | h | h | h <;> subst a <;> exact mem_Icc.mpr ⟨by decide, by decide⟩
  have h := bound 1 exampleSet sub example_admissible
  have upper : (exampleSet.filter (fun x => 650*1 < 2*x)).card = 5 := by decide
  have top : (Ioc (649*1) (650*1) ∩ exampleSet).card = 0 := by decide
  rw [upper, top] at h
  omega

end Erdos13UpperSharp







namespace OMA.Erdos13Upper

open Finset
open scoped Pointwise

theorem small_quotient_single_class {a r : ℕ} (T : Finset ℕ)
    (positive : 0 < a) (nonempty : T.Nonempty) (arity : 0 < r) (small : a ≤ r + 1)
    (free : ∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬ a ∣ ∑ i, b i) :
    ∃ q : ℕ, 0 < q ∧ q ∣ a ∧ (∀ x ∈ T, ¬q ∣ x) ∧
      ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y := by
  classical
  let _ : NeZero a := ⟨Nat.ne_of_gt positive⟩
  let D := T.image (fun x : ℕ => (x : ZMod a))
  have hz : 0 ∉ r • D := OMA.avoidZeroMod T free
  have bound := OMA.rfoldQuotientCardOfGrowth D r (nonempty.image _) hz (@OMA.aperiodicTwoSetGrowth)
  let H := AddAction.stabilizer (ZMod a) ((r • D : Finset (ZMod a)) : Set (ZMod a))
  obtain ⟨q,h,hq,hh,period,avoid,count⟩ := naturalIndex H T r bound.1 bound.2
  have index_le : q ≤ a := calc
    q = q*1 := (Nat.mul_one _).symm
    _ ≤ q*h := Nat.mul_le_mul_left q hh
    _ = a := period.symm
  let R := T.image (fun x => x % q)
  have one : R.card ≤ 1 := by
    by_contra! nope
    have two := Nat.mul_le_mul_left r (show 2 ≤ R.card by omega)
    change r * R.card ≤ q+r-2 at count
    rw [Nat.mul_two] at two
    omega
  refine ⟨q,hq,⟨h,period⟩,avoid,?_⟩
  intro x hx y hy
  exact Finset.card_le_one.mp one (x%q) (Finset.mem_image_of_mem _ hx)
    (y%q) (Finset.mem_image_of_mem _ hy)

theorem m_one_obstruction {r : ℕ} (arity : 0 < r) {S : Finset ℕ}
    (interval : S ⊆ Ioc ((r+1)/2) (r+1)) (admissible : Admissible r S)
    (a : ℕ) (inside : a ∈ S) (least : ∀ x ∈ S, a ≤ x) (later : (S.erase a).Nonempty) :
    ∃ q : ℕ, 0 < q ∧ q ∣ a ∧ (∀ x ∈ S.erase a, ¬q ∣ x) ∧
      ∀ x ∈ S.erase a, ∀ y ∈ S.erase a, Nat.ModEq q x y := by
  have bounds := Finset.mem_Ioc.mp (interval inside)
  apply small_quotient_single_class (S.erase a) (by omega) later arity bounds.2
  intro b hb
  apply admissible a inside b
  · exact fun i => Finset.mem_of_mem_erase (hb i)
  · intro i
    have h := Finset.mem_erase.mp (hb i)
    exact lt_of_le_of_ne (least (b i) h.2) (Ne.symm h.1)
end OMA.Erdos13Upper



/-!
# A quotient obstruction for repeated sums in Erdős 13

Append this companion to the complete upper-half proof. All declarations live
in a separate namespace from the submitted theorem.
-/

namespace OMA.Erdos13Upper.Sharp

open Finset
open scoped Pointwise

/-- The full repeated sumset omits zero in the cyclic quotient used for
Kneser's cardinal estimate. -/
theorem rfoldQuotientAvoidanceAndCard {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) (r : ℕ) (hne : D.Nonempty)
    (h0 : 0 ∉ r • D) :
    let H := AddAction.stabilizer G ((r • D : Finset G) : Set G)
    letI := Classical.decEq (G ⧸ H)
    let C := D.image (QuotientAddGroup.mk' H)
    0 ∉ r • C ∧ r * C.card + 2 ≤ Nat.card (G ⧸ H) + r := by
  classical
  let S := r • D
  let H := AddAction.stabilizer G (S : Set G)
  let Q := G ⧸ H
  letI : DecidableEq Q := Classical.decEq Q
  let π : G →+ Q := QuotientAddGroup.mk' H
  let C := D.image π
  change (0 : Q) ∉ r • C ∧ r * C.card + 2 ≤ Nat.card Q + r
  constructor
  · have he : S.image π = r • C := Finset.image_nsmul π D r
    rw [← he]
    intro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    have hxH : x ∈ H := (QuotientAddGroup.eq_zero_iff x).mp hx0
    have hn := (AddAction.mem_stabilizer_set.mp (H.neg_mem hxH) x).2 hx
    exact h0 (by simpa [vadd_eq_add] using hn)
  · exact (OMA.rfoldQuotientCardOfGrowth D r hne h0 (@OMA.aperiodicTwoSetGrowth)).2

/-- The natural quotient index excludes all r-fold repetitions of individual
survivors. The residue cardinality bound uses the same modulus. -/
theorem naturalIndexForRepeatedSums {a : ℕ} [NeZero a] (H : AddSubgroup (ZMod a)) (T : Finset ℕ) (r : ℕ) :
    letI := Classical.decEq (ZMod a ⧸ H)
    let P := (T.image (fun x : ℕ => (x : ZMod a))).image (QuotientAddGroup.mk' H)
    0 ∉ r • P → r * P.card + 2 ≤ Nat.card (ZMod a ⧸ H) + r →
    ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ a = q*h ∧
      (∀ x ∈ T, ¬q ∣ r*x) ∧ r*(T.image (fun x => x%q)).card ≤ q+r-2 := by
  classical
  let Q := ZMod a ⧸ H
  letI : DecidableEq Q := Classical.decEq Q
  let π : ZMod a →+ Q := QuotientAddGroup.mk' H
  let g := π 1
  let q := addOrderOf g
  let P := (T.image (fun x : ℕ => (x : ZMod a))).image π
  change 0 ∉ r • P → r*P.card+2 ≤ Nat.card Q+r → _
  intro avoid count
  have mult (n : ℕ) : n • g = π (n : ZMod a) := by
    change n • π (1 : ZMod a) = _
    rw [← map_nsmul]
    simp
  have card : q = Nat.card Q := by
    apply addOrderOf_eq_card_of_forall_mem_multiples
    intro z
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective H z
    exact ⟨u.val, (mult u.val).trans (congrArg π (ZMod.natCast_zmod_val u))⟩
  have qpos : 0 < q := card.trans_gt Nat.card_pos
  have div : q ∣ a := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mult, ZMod.natCast_self, map_zero]
  obtain ⟨h, period⟩ := div
  have hpos : 0 < h := by
    by_contra hz
    have he : h=0 := by omega
    exact NeZero.ne a (by simpa [he] using period)
  have inP {x : ℕ} (hx : x ∈ T) : π (x : ZMod a) ∈ P :=
    mem_image.mpr ⟨_, mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
  refine ⟨q,h,qpos,hpos,period,?_,?_⟩
  · intro x hx divides
    have hz : (r*x) • g = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).1 divides
    have hxg : x • g ∈ P := (mult x).symm ▸ inP hx
    have hmem : r • (x • g) ∈ r • P := Finset.nsmul_mem_nsmul hxg
    have scaled : r • (x • g) = 0 := (mul_nsmul' g r x).symm.trans hz
    exact avoid (scaled ▸ hmem)
  · let R := T.image (fun x => x%q)
    have maps : Set.MapsTo (fun k : ℕ => k • g) (R : Set ℕ) (P : Set Q) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      change (x % q) • g ∈ P
      rw [show (x%q) • g = x • g by exact mod_addOrderOf_nsmul g x, mult]
      exact inP hx
    have bound (k : ℕ) (hk : k ∈ R) : k < q := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hk
      exact Nat.mod_lt _ qpos
    have inj : Set.InjOn (fun k : ℕ => k • g) (R : Set ℕ) := by
      intro k hk l hl eq
      have eq' : k % q = l % q := nsmul_inj_mod.mp eq
      simpa [Nat.mod_eq_of_lt (bound k hk), Nat.mod_eq_of_lt (bound l hl)] using eq'
    have bound' := Nat.mul_le_mul_left r (Finset.card_le_card_of_injOn _ maps inj)
    change r*R.card ≤ _
    omega

/-- For a nonempty set of larger elements whose r-term sums all avoid
multiples of a, one divisor of a gives both the weighted obstruction and
the Kneser residue bound. -/
theorem repeatedSumObstruction {a r : ℕ} (T : Finset ℕ) (ha : 0 < a) (hn : T.Nonempty)
    (free : ∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬a ∣ ∑ i, b i) :
    ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ a = q*h ∧
      (∀ x ∈ T, ¬q ∣ r*x) ∧ r*(T.image (fun x => x%q)).card ≤ q+r-2 := by
  classical
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  let D := T.image (fun x : ℕ => (x : ZMod a))
  have hz : 0 ∉ r • D := OMA.avoidZeroMod T free
  have bound := rfoldQuotientAvoidanceAndCard D r (hn.image _) hz
  let H := AddAction.stabilizer (ZMod a) ((r • D : Finset (ZMod a)) : Set (ZMod a))
  exact naturalIndexForRepeatedSums H T r bound.1 bound.2

end OMA.Erdos13Upper.Sharp


/-! The arithmetic prime weight from a singleton residue obstruction. Append
this companion after the five prime-witness lemmas in SharpDeletions. -/

namespace OMA.Erdos13Upper.Sharp

open scoped BigOperators

/-- The selected prime contributes its power immediately above its exponent in
r. Its possibly higher witness power also excludes every surviving pivot. -/
theorem weighted_deletion_prime {a q L r : ℕ} (hr : r ≠ 0) (T : Finset ℕ)
    (hne : T.Nonempty) (hqa : q ∣ a) (previous : ∀ x ∈ T, Nat.ModEq L a x)
    (single : ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y)
    (avoids : ∀ x ∈ T, ¬q ∣ r*x) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ r.factorization p + 1 ≤ e ∧
      p ^ (r.factorization p + 1) ∣ q ∧ (¬p ^ e ∣ L) ∧
      (∀ x ∈ T, ¬p ^ e ∣ x) ∧ p * L ∣ Nat.lcm L q := by
  obtain ⟨b, hb⟩ := hne
  have dqa : q ∣ r*a := dvd_mul_of_dvd_right hqa r
  obtain ⟨p, e, hp, hd, hrb, hnew, gain⟩ :=
    deletion_prime dqa ((previous b hb).mul_left r) (avoids b hb)
  have hnr : ¬p ^ e ∣ r := fun h => hrb (dvd_mul_of_dvd_left h b)
  have hnb : ¬p ^ e ∣ b := fun h => hrb (dvd_mul_of_dvd_right h r)
  have exponent : r.factorization p + 1 ≤ e := by
    by_contra h
    exact hnr ((hp.pow_dvd_iff_le_factorization hr).2 (by omega))
  refine ⟨p, e, hp, hd, exponent, (pow_dvd_pow p exponent).trans hd,
    hnew, ?_, gain⟩
  intro x hx hpx
  have hbx : Nat.ModEq (p ^ e) b x := Nat.ModEq.of_dvd hd (single b hb x hx)
  exact hnb (Nat.modEq_zero_iff_dvd.mp (hbx.trans (Nat.modEq_zero_iff_dvd.mpr hpx)))

/-- Distinct prime weights present individually in an integer have their
whole product present in it. -/
theorem prime_weight_product_dvd (r L : ℕ) (B : Finset ℕ)
    (primes : ∀ p ∈ B, Nat.Prime p)
    (divides : ∀ p ∈ B, p ^ (r.factorization p + 1) ∣ L) :
    (∏ p ∈ B, p ^ (r.factorization p + 1)) ∣ L := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hpB ih =>
    have prime_p := primes p (Finset.mem_insert_self p B)
    have prime_B : ∀ j ∈ B, Nat.Prime j :=
      fun j hj => primes j (Finset.mem_insert_of_mem hj)
    have rest := ih prime_B (fun j hj => divides j (Finset.mem_insert_of_mem hj))
    have cop : Nat.Coprime (p ^ (r.factorization p + 1))
        (∏ j ∈ B, j ^ (r.factorization j + 1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      have hpj : p ≠ j := fun he => hpB (he.symm ▸ hj)
      exact (((Nat.coprime_primes prime_p (prime_B j hj)).2 hpj).pow_left _).pow_right _
    obtain ⟨k, hk⟩ := divides p (Finset.mem_insert_self p B)
    rw [hk] at rest
    obtain ⟨d, hd⟩ := cop.symm.dvd_of_dvd_mul_left rest
    refine ⟨d, ?_⟩
    rw [Finset.prod_insert hpB, hk, hd, Nat.mul_assoc]

end OMA.Erdos13Upper.Sharp


/-! The finite-state invariant for prime-weight deletions. Append after the
prime-witness and prime-weight companion declarations. -/

namespace OMA.Erdos13Upper.Sharp

open scoped BigOperators

/-- The current suffix occupies one class modulo L. Each marked prime has
already supplied its weight and has a witness power missing from the suffix. -/
structure PrimeDeletionState (r L : ℕ) (S marks : Finset ℕ) : Prop where
  common : ∀ x ∈ S, ∀ y ∈ S, Nat.ModEq L x y
  primes : ∀ p ∈ marks, Nat.Prime p
  weights : ∀ p ∈ marks, p ^ (r.factorization p + 1) ∣ L
  witness : ∀ p ∈ marks, ∃ e : ℕ, p ^ e ∣ L ∧ ∀ x ∈ S, ¬p ^ e ∣ x

theorem initial_prime_deletion_state (r : ℕ) (S : Finset ℕ) :
    PrimeDeletionState r 1 S ∅ := by
  constructor
  · intro x _ y _
    exact (Nat.mod_one x).trans (Nat.mod_one y).symm
  · simp
  · simp
  · simp

theorem PrimeDeletionState.product_le {r L : ℕ} {S marks : Finset ℕ}
    (st : PrimeDeletionState r L S marks) (pos : 0 < L) :
    (∏ p ∈ marks, p ^ (r.factorization p + 1)) ≤ L :=
  Nat.le_of_dvd pos (prime_weight_product_dvd r L marks st.primes st.weights)

/-- Removing a pivot with a singleton survivor class appends one fresh mark
and preserves the entire invariant at the new least common multiple. -/
theorem PrimeDeletionState.advance {r L q a : ℕ} {S T marks : Finset ℕ}
    (st : PrimeDeletionState r L S marks) (hr : r ≠ 0) (ha : a ∈ S)
    (hs : T ⊆ S) (hne : T.Nonempty) (hqa : q ∣ a)
    (single : ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y)
    (avoid : ∀ x ∈ T, ¬q ∣ r*x) :
    ∃ p : ℕ, p ∉ marks ∧
      PrimeDeletionState r (Nat.lcm L q) T (insert p marks) := by
  obtain ⟨p, e, hp, hd, _, weight, hnew, miss, _⟩ :=
    weighted_deletion_prime hr T hne hqa (fun x hx => st.common a ha x (hs hx)) single avoid
  have fresh : p ∉ marks := by
    intro already
    obtain ⟨f, previous, hmiss⟩ := st.witness p already
    exact (distinct_deletion_primes previous (hmiss a ha) hd hqa hnew) rfl
  refine ⟨p, fresh, ?_⟩
  constructor
  · intro x hx y hy
    exact Nat.mod_lcm (st.common x (hs hx) y (hs hy)) (single x hx y hy)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact hp
    · exact st.primes j old
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact weight.trans (Nat.dvd_lcm_right L q)
    · exact (st.weights j old).trans (Nat.dvd_lcm_left L q)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact ⟨e, hd.trans (Nat.dvd_lcm_right L q), miss⟩
    · obtain ⟨f, pow, hmiss⟩ := st.witness j old
      exact ⟨f, pow.trans (Nat.dvd_lcm_left L q), fun x hx => hmiss x (hs hx)⟩

end OMA.Erdos13Upper.Sharp




/-! Terminal residue counts for the optimal upper-half constant of Erdős 13. -/

namespace Erdos13SharpTerminal

private theorem cancel_right {x y q : ℕ} (h : x*q ≤ y*q) (hq : 0 < q) :
    x ≤ y := by
  apply Nat.le_of_not_gt
  intro contrary
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right contrary hq)

/-- At most three residue classes cost at most four rounding units,
including the pivot. -/
theorem few_classes {r m a q c s top : ℕ} (hr : 7 ≤ r)
    (q_large : r+2 ≤ q) (kneser : r*c ≤ q+r-2) (few : c ≤ 3)
    (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m) (top_lt : top < s)
    (tail_count : q*(s-1) ≤ c*((r+1)*m-a+q))
    (low_count : q*(s-top-1) ≤ c*(r*m-a+q)) :
    (r+1)*s ≤ r*m+top+4*(r+1) := by
  have density := Erdos13SharpWeights.middle_density (by omega : 2 ≤ r) q_large kneser
  have bound := Erdos13SharpWeights.weighted_suffix_bound (by omega : 0 < q)
    half minimum_le top_lt density tail_count low_count
  have rounding := Nat.mul_le_mul_left (r+1) (show c+1 ≤ 4 by omega)
  rw [Nat.mul_comm (r+1) 4] at rounding
  omega

/-- A fibre of at most three points has total tail cost bounded using the
unweighted count and the length of the interval below the top block. -/
theorem short_fibres {r m a q h c s top : ℕ} (hr : 7 ≤ r) (hs : 0 < s)
    (period : a = q*h) (kneser : r*c ≤ q+r-2) (short : h ≤ 3)
    (minimum_le : a ≤ r*m) (top_le : top ≤ s)
    (fibres : s-1 ≤ c*h) (outside : s-top ≤ r*m-a+1) :
    (r+1)*s ≤ r*m+top+4*(r+1) := by
  have class_bound : r*c ≤ q+(r-2) := by omega
  have tail : r*(s-1) ≤ a+(r-2)*h := calc
    r*(s-1) ≤ r*(c*h) := Nat.mul_le_mul_left r fibres
    _ = (r*c)*h := (Nat.mul_assoc _ _ _).symm
    _ ≤ (q+(r-2))*h := Nat.mul_le_mul_right h class_bound
    _ = a+(r-2)*h := by rw [Nat.add_mul, ← period]
  have loss := Nat.mul_le_mul (show r-2 ≤ r+1 by omega) short
  have s_eq : s = (s-1)+1 := by omega
  have restore : r*s = r*(s-1)+r := calc
    r*s = r*((s-1)+1) := congrArg (r*·) s_eq
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Monotonicity of the Kneser density at four occupied classes. -/
theorem four_class_density {r q c : ℕ} (hr : 2 ≤ r) (four : 4 ≤ c)
    (kneser : r*c ≤ q+r-2) : (3*r+2)*c ≤ 4*q := by
  have k : r*c+2 ≤ q+r := by omega
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r=i+2 := ⟨r-2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, c=j+4 := ⟨c-4, by omega⟩
  nlinarith only [k, Nat.zero_le (i*j)]

private theorem terminal_ratio {r : ℕ} (hr : 7 ≤ r) :
    5*(r+1)*(r+1) ≤ r*(2*(3*r+2)) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r=i+7 := ⟨r-7, by omega⟩
  nlinarith only [Nat.zero_le i, Nat.zero_le (i*i)]

/-- With at least four classes and four points per full fibre, the tail
alone fits in the main term. Only the pivot needs to be restored. -/
theorem many_classes_long_fibres {r m a q h c s : ℕ} (hr : 7 ≤ r)
    (hs : 0 < s) (hq : 0 < q) (half : (r+1)*m < 2*a) (a_le : a ≤ (r+1)*m)
    (period : a = q*h) (kneser : r*c ≤ q+r-2) (hc : 4 ≤ c) (hh : 4 ≤ h)
    (fibres : q*(s-1) ≤ c*((r+1)*m-a+q)) :
    (r+1)*s ≤ r*m+(r+1) := by
  let n := (r+1)*m
  let t := s-1
  let len := n-a+q
  change q*t ≤ c*len at fibres
  change n < 2*a at half
  change a ≤ n at a_le
  have density := four_class_density (by omega : 2 ≤ r) hc kneser
  have q4 : 4*q ≤ a := calc
    4*q ≤ h*q := Nat.mul_le_mul_right q hh
    _ = a := by rw [Nat.mul_comm, ← period]
  have length_bound : 8*len ≤ 5*n := by dsimp [len]; omega
  have cross : (8*((3*r+2)*t))*q ≤ (20*n)*q := by
    have count := Nat.mul_le_mul_left (8*(3*r+2)) fibres
    have combined := Nat.mul_le_mul density length_bound
    nlinarith only [count, combined]
  have unscaled := cancel_right cross hq
  have tail_ratio : (2*(3*r+2))*t ≤ 5*n := by nlinarith only [unscaled]
  have scaled : ((r+1)*t)*(2*(3*r+2)) ≤ (r*m)*(2*(3*r+2)) := by
    have count := Nat.mul_le_mul_left (r+1) tail_ratio
    have ratio := Nat.mul_le_mul_right m (terminal_ratio hr)
    dsimp [n] at count
    nlinarith only [count, ratio]
  have tail := cancel_right scaled (by omega : 0 < 2*(3*r+2))
  have restore : s=t+1 := by dsimp [t]; omega
  calc
    (r+1)*s = (r+1)*(t+1) := congrArg (fun k : ℕ => (r+1)*k) restore
    _ = (r+1)*t+(r+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ r*m+(r+1) := Nat.add_le_add_right tail _

/-- For every quotient with at least r+2 classes in the ambient quotient
group, all three fibre regimes have the same uniform terminal allowance. -/
theorem terminal_bound {r m a q h c s top : ℕ}
    (hr : 7 ≤ r) (q_large : r+2 ≤ q) (kneser : r*c ≤ q+r-2)
    (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m) (top_lt : top < s)
    (period : a = q*h) (fibres : s-1 ≤ c*h)
    (tail_count : q*(s-1) ≤ c*((r+1)*m-a+q))
    (low_count : q*(s-top-1) ≤ c*(r*m-a+q))
    (outside : s-top ≤ r*m-a+1) :
    (r+1)*s ≤ r*m+top+4*(r+1) := by
  by_cases few : c ≤ 3
  · exact few_classes hr q_large kneser few half minimum_le top_lt tail_count low_count
  by_cases short : h ≤ 3
  · exact short_fibres hr (by omega : 0 < s) period kneser short minimum_le
      (Nat.le_of_lt top_lt) fibres outside
  have a_le : a ≤ (r+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have bound := many_classes_long_fibres hr (by omega : 0 < s) (by omega : 0 < q)
    half a_le period kneser (by omega : 4 ≤ c) (by omega : 4 ≤ h) tail_count
  omega

end Erdos13SharpTerminal




/-! Apply the terminal quotient estimate to the actual finite upper-half suffix. -/

namespace Erdos13SharpTerminal

open Finset

/-- A large Kneser quotient at the minimum finishes the suffix estimate. -/
theorem terminal_finset {r m a q h : ℕ} (S : Finset ℕ)
    (hr : 7 ≤ r) (q_large : r+2 ≤ q) (period : a = q*h)
    (ha : a ∈ S) (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m)
    (between : ∀ x ∈ S, a ≤ x ∧ x ≤ (r+1)*m)
    (kneser : r*((S.erase a).image (fun x => x%q)).card ≤ q+r-2) :
    (r+1)*S.card ≤ r*m+(S.filter (r*m < ·)).card+4*(r+1) := by
  classical
  let T := S.erase a
  let P := S.filter (fun x => ¬r*m < x)
  let V := P.erase a
  let top := (S.filter (r*m < ·)).card
  let c := (T.image (fun x => x%q)).card
  change r*c ≤ _ at kneser
  change (r+1)*S.card ≤ r*m+top+4*(r+1)
  have qpos : 0 < q := by omega
  have haP : a ∈ P := mem_filter.mpr ⟨ha, Nat.not_lt_of_ge minimum_le⟩
  have p_pos : 0 < P.card := Finset.card_pos.mpr ⟨a, haP⟩
  have split : top+P.card = S.card := S.card_filter_add_card_filter_not (r*m < ·)
  have t_card : T.card = S.card-1 := Finset.card_erase_of_mem ha
  have v_card : V.card = P.card-1 := Finset.card_erase_of_mem haP
  have v_card' : V.card = S.card-top-1 := by omega
  have tail_interval : T ⊆ Ioc a ((r+1)*m) := by
    intro x hx
    obtain ⟨hne, hs⟩ := mem_erase.mp hx
    obtain ⟨lower, upper⟩ := between x hs
    exact mem_Ioc.mpr ⟨lt_of_le_of_ne lower hne.symm, upper⟩
  have low_interval : P ⊆ Icc a (r*m) := by
    intro x hx
    obtain ⟨hs, low⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(between x hs).1, Nat.le_of_not_gt low⟩
  have v_interval : V ⊆ Ioc a (r*m) := by
    intro x hx
    obtain ⟨hne, hp⟩ := mem_erase.mp hx
    obtain ⟨lower, upper⟩ := mem_Icc.mp (low_interval hp)
    exact mem_Ioc.mpr ⟨lt_of_le_of_ne lower hne.symm, upper⟩
  have v_sub : V ⊆ T := by
    intro x hx
    obtain ⟨hne, hp⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨hne, (mem_filter.mp hp).1⟩
  have fewer_classes : (V.image (fun x => x%q)).card ≤ c := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x, v_sub hx, rfl⟩
  have low : q*V.card ≤ c*(r*m-a+q) :=
    (mul_card_le_residue_span V qpos v_interval).trans
      (Nat.mul_le_mul_right _ fewer_classes)
  rw [v_card'] at low
  have count : q*T.card ≤ c*((r+1)*m-a+q) := mul_card_le_residue_span T qpos tail_interval
  have fibres : T.card ≤ c*h := card_le_residue_mul_h T qpos tail_interval half period
  rw [t_card] at count fibres
  have outside := Finset.card_le_card low_interval
  rw [Nat.card_Icc] at outside
  exact terminal_bound hr q_large kneser half minimum_le (by omega : top < S.card)
    period fibres count low (by omega)

private theorem single_span {q lo hi b : ℕ} (T : Finset ℕ) (qpos : 0 < q)
    (sub : T ⊆ Ioc lo hi) (common : ∀ x ∈ T, x%q=b) :
    q*T.card ≤ hi-lo+(q-1) := by
  classical
  have image_sub : T.image (fun x => x%q) ⊆ {b} := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_singleton.mpr (common x hx)
  have at_most := Finset.card_le_card image_sub
  rw [Finset.card_singleton] at at_most
  let w := hi-lo+(q-1)
  have count : T.card ≤ w/q := calc
    T.card ≤ (T.image (fun x => x%q)).card*(w/q) := card_le_residues_mul_ceiling T qpos sub
    _ ≤ 1*(w/q) := Nat.mul_le_mul_right _ at_most
    _ = w/q := Nat.one_mul _
  change q*T.card ≤ w
  have scaled := Nat.mul_le_mul_left q count
  have div := Nat.mod_add_div w q
  omega

/-- The exact one-class stopping estimate, with the rounding at the open
left endpoint accounted for when the upper endpoint is odd. -/
theorem single_class_terminal {r m L b : ℕ} (S : Finset ℕ)
    (hr : 7 ≤ r) (Llarge : r+2 ≤ 2*L)
    (interval : S ⊆ Ioc (((r+1)*m)/2) ((r+1)*m))
    (common : ∀ x ∈ S, x%L=b) :
    (r+1)*S.card ≤ r*m+(S.filter (r*m < ·)).card+(r+1) := by
  classical
  let n := (r+1)*m
  let a := (n+1)/2
  let P := S.filter (fun x => ¬r*m < x)
  change S ⊆ Ioc (n/2) n at interval
  have Lpos : 0 < L := by omega
  have n_le : n ≤ 2*(r*m) := calc
    n ≤ (2*r)*m := Nat.mul_le_mul_right m (show r+1 ≤ 2*r by omega)
    _ = 2*(r*m) := Nat.mul_assoc _ _ _
  have a_le : a ≤ n := by dsimp [a]; omega
  have a_low : a ≤ r*m := by dsimp [a]; omega
  have half : n ≤ 2*a := by dsimp [a]; omega
  have high := single_span S Lpos interval common
  have p_interval : P ⊆ Ioc (n/2) (r*m) := by
    intro x hx
    obtain ⟨hs, hl⟩ := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (interval hs)).1, Nat.le_of_not_gt hl⟩
  have low := single_span P Lpos p_interval (fun x hx => common x (mem_filter.mp hx).1)
  have high' : L*S.card ≤ 1*(n-a+L) := by
    dsimp [a]
    omega
  have low' : L*P.card ≤ 1*(r*m-a+L) := by
    dsimp [a]
    omega
  have bound := Erdos13SharpWeights.weighted_tail_core (r := r) (m := m) (a := a) Lpos half
    (Nat.sub_add_cancel a_le) (Nat.sub_add_cancel a_low)
    (show (r+2)*1 ≤ 2*L by omega) high' low'
  have split : (S.filter (r*m < ·)).card+P.card = S.card :=
    S.card_filter_add_card_filter_not (r*m < ·)
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Erdos13SharpTerminal

/-! The arithmetic upper bound for all interval lengths. This companion uses
the sharpened quotient, prime weights, deletion state and finite terminal estimates. -/

namespace OMA.Erdos13Upper.Sharp

open Finset
open scoped BigOperators

/-- Any upper bound for the cardinality of prime-weight sets at threshold Y
can be used as an explicit budget in the descent. -/
def PrimeWeightBudget (r Y K : ℕ) : Prop :=
  ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) →
    (∏ p ∈ B, p ^ (r.factorization p + 1)) ≤ Y → B.card ≤ K

private theorem small_index_common {r q : ℕ} (T : Finset ℕ)
    (hr : 7 ≤ r) (hq : q < r+2)
    (kneser : r*(T.image (fun x => x%q)).card ≤ q+r-2) :
    ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y := by
  have hc : (T.image (fun x => x%q)).card ≤ 1 := by
    by_contra hn
    have two : 2 ≤ (T.image (fun x => x%q)).card := by omega
    have bound := Nat.mul_le_mul_left r two
    rw [Nat.mul_two] at bound
    omega
  intro x hx y hy
  exact Finset.card_le_one.mp hc _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

/-- A suffix is terminal or has a least element whose removal preserves
one residue class and excludes all repeated r-fold multiples. -/
private theorem terminal_or_deletion {r m : ℕ} (hr : 7 ≤ r) (S : Finset ℕ)
    (interval : S ⊆ Ioc (((r+1)*m)/2) ((r+1)*m)) (adm : Admissible r S) :
    (r+1)*S.card ≤ r*m+(S.filter (r*m < ·)).card+4*(r+1) ∨
      ∃ a q : ℕ, a ∈ S ∧ 0 < q ∧ q ∣ a ∧ (S.erase a).Nonempty ∧
        (∀ x ∈ S.erase a, ∀ y ∈ S.erase a, Nat.ModEq q x y) ∧
        (∀ x ∈ S.erase a, ¬q ∣ r*x) := by
  classical
  by_cases hn : S.Nonempty
  · let a := S.min' hn
    have ha : a ∈ S := S.min'_mem hn
    have least : ∀ x ∈ S, a ≤ x := fun x hx => S.min'_le x hx
    have half : (r+1)*m < 2*a := by
      have hx := (Finset.mem_Ioc.mp (interval ha)).1
      omega
    have apos : 0 < a := by omega
    have between : ∀ x ∈ S, a ≤ x ∧ x ≤ (r+1)*m :=
      fun x hx => ⟨least x hx, (Finset.mem_Ioc.mp (interval hx)).2⟩
    by_cases low : a ≤ r*m
    · let T := S.erase a
      by_cases hT : T.Nonempty
      · have free : ∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬a ∣ ∑ i, b i := by
          intro b hb
          apply adm a ha b
          · exact fun i => Finset.mem_of_mem_erase (hb i)
          · intro i
            obtain ⟨ne, mem⟩ := Finset.mem_erase.mp (hb i)
            exact lt_of_le_of_ne (least _ mem) ne.symm
        obtain ⟨q, h, qpos, _, period, avoids, kneser⟩ :=
          repeatedSumObstruction T apos hT free
        by_cases big : r+2 ≤ q
        · exact Or.inl (Erdos13SharpTerminal.terminal_finset S hr big period ha
              half low between kneser)
        · exact Or.inr ⟨a, q, ha, qpos, ⟨h, period⟩, hT,
              small_index_common T hr (by omega) kneser, avoids⟩
      · left
        have empty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        have one : T.card + 1 = S.card := Finset.card_erase_add_one ha
        rw [empty, Finset.card_empty] at one
        rw [show S.card = 1 by omega, Nat.mul_one]
        omega
    · left
      have top : ∀ x ∈ S, r*m < x := fun x hx => lt_of_lt_of_le (by omega) (least x hx)
      have all : S.filter (r*m < ·) = S := Finset.filter_true_of_mem top
      have sub : S ⊆ Ioc (r*m) ((r+1)*m) :=
        fun x hx => Finset.mem_Ioc.mpr ⟨top x hx, (between x hx).2⟩
      have scl := Finset.card_le_card sub
      rw [Nat.card_Ioc, Nat.add_mul, Nat.one_mul] at scl
      have sb := Nat.mul_le_mul_left r (show S.card ≤ m by omega)
      rw [all, Nat.add_mul, Nat.one_mul]
      omega
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The invariant counts all previous deletions. A crossing of the lcm
threshold terminates immediately and costs at most two additional points. -/
theorem suffix_prime_weight_estimate {r m K : ℕ} (hr : 7 ≤ r)
    (budget : PrimeWeightBudget r ((r+1)/2) K) :
    ∀ S : Finset ℕ, ∀ (L : ℕ) (marks : Finset ℕ),
      S ⊆ Ioc (((r+1)*m)/2) ((r+1)*m) → Admissible r S →
      PrimeDeletionState r L S marks → 0 < L → 2*L < r+2 →
      (r+1)*(S.card+marks.card) ≤ r*m+(S.filter (r*m < ·)).card+(r+1)*(K+4) := by
  classical
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro L marks interval adm st Lpos Lsmall
  have used : marks.card ≤ K := budget marks st.primes
    ((st.product_le Lpos).trans (by omega))
  have paid := Nat.mul_le_mul_left (r+1) used
  obtain good | ⟨a, q, ha, qpos, hqa, hne, single, avoids⟩ :=
    terminal_or_deletion hr S interval adm
  · nlinarith only [good, paid]
  · let T := S.erase a
    let M := Nat.lcm L q
    have sub : T ⊆ S := Finset.erase_subset _ _
    have nextInterval : T ⊆ Ioc (((r+1)*m)/2) ((r+1)*m) :=
      fun x hx => interval (sub hx)
    have admT : Admissible r T :=
      fun x hx b hb hlt => adm x (sub hx) b (fun i => sub (hb i)) hlt
    have Mpos : 0 < M := Nat.lcm_pos Lpos qpos
    obtain ⟨p, fresh, next⟩ := st.advance (by omega) ha sub hne hqa single avoids
    have cardS : S.card = T.card+1 := (Finset.card_erase_add_one ha).symm
    have topBound : (T.filter (r*m < ·)).card ≤ (S.filter (r*m < ·)).card :=
      Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
        ⟨sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
    by_cases large : r+2 ≤ 2*M
    · obtain ⟨b, hb⟩ := hne
      have goodT := Erdos13SharpTerminal.single_class_terminal (L := M) (b := b%M)
        T hr large nextInterval (fun x hx => next.common x hx b hb)
      rw [cardS]
      nlinarith only [goodT, paid, topBound, Nat.zero_le r]
    · have again := ih T (Finset.erase_ssubset ha) M (insert p marks) nextInterval
          admT next Mpos (by omega)
      have counts : T.card+(insert p marks).card = S.card+marks.card := by
        rw [Finset.card_insert_of_notMem fresh, cardS]
        omega
      rw [counts] at again
      omega

/-- The original upper-half quantity is at most (r+1)(K+4) above its
linear and terminal terms, for every prime-weight cardinal budget K. -/
theorem upperHalfOfPrimeWeightBudget {r m K : ℕ} (hr : 7 ≤ r)
    (budget : PrimeWeightBudget r ((r+1)/2) K) (A : Finset ℕ)
    (sub : A ⊆ Icc 1 ((r+1)*m)) (adm : Admissible r A) :
    (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
      r*m+(Ioc (r*m) ((r+1)*m) ∩ A).card+(r+1)*(K+4) := by
  classical
  let S := A.filter (fun x => (r+1)*m < 2*x)
  have subS : S ⊆ A := Finset.filter_subset _ _
  have interval : S ⊆ Ioc (((r+1)*m)/2) ((r+1)*m) := by
    intro x hx
    obtain ⟨ha, half⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp (sub ha)).2⟩
  have admS : Admissible r S :=
    fun x hx b hb hlt => adm x (subS hx) b (fun i => subS (hb i)) hlt
  have estimate := suffix_prime_weight_estimate hr budget S 1 ∅ interval admS
    (initial_prime_deletion_state r S) (by omega) (by omega)
  simp only [Finset.card_empty, Nat.add_zero] at estimate
  have top : (S.filter (r*m < ·)).card ≤ (Ioc (r*m) ((r+1)*m) ∩ A).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem, above⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨above, (Finset.mem_Ioc.mp (interval mem)).2⟩, subS mem⟩
  change (r+1)*S.card ≤ _
  omega

end OMA.Erdos13Upper.Sharp


/-! The canonical arithmetic budget is the least upper bound on admissible
prime-set sizes. Append this companion after SharpDescentDelta. -/

namespace OMA.Erdos13Upper.Sharp

open scoped BigOperators

private theorem card_succ_le_weight_product (r : ℕ) (B : Finset ℕ)
    (primes : ∀ p ∈ B, Nat.Prime p) :
    B.card+1 ≤ ∏ p ∈ B, p ^ (r.factorization p + 1) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hpB ih =>
    have hp := primes p (Finset.mem_insert_self p B)
    have rest := ih (fun j hj => primes j (Finset.mem_insert_of_mem hj))
    have hw : 2 ≤ p ^ (r.factorization p + 1) := calc
      2 ≤ p := hp.two_le
      _ = 1*p := by simp
      _ ≤ p ^ (r.factorization p) * p :=
        Nat.mul_le_mul_right p (Nat.pow_pos hp.pos)
      _ = p ^ (r.factorization p + 1) := by rw [pow_succ]
    have doubled := Nat.mul_le_mul_right (∏ j ∈ B, j ^ (r.factorization j + 1)) hw
    rw [Finset.card_insert_of_notMem hpB, Finset.prod_insert hpB]
    omega

private theorem exists_prime_weight_budget (r Y : ℕ) : ∃ K, PrimeWeightBudget r Y K := by
  refine ⟨Y, ?_⟩
  intro B primes fits
  exact (Nat.le_succ B.card).trans ((card_succ_le_weight_product r B primes).trans fits)

/-- The largest number of distinct prime weights whose product is at most Y,
expressed as the least upper bound on the possible cardinalities. -/
noncomputable def primeWeightCount (r Y : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_prime_weight_budget r Y)

theorem primeWeightCount_budget (r Y : ℕ) :
    PrimeWeightBudget r Y (primeWeightCount r Y) := by
  classical
  exact Nat.find_spec (exists_prime_weight_budget r Y)

theorem primeWeightCount_le {r Y K : ℕ} (budget : PrimeWeightBudget r Y K) :
    primeWeightCount r Y ≤ K := by
  classical
  exact Nat.find_min' (exists_prime_weight_budget r Y) budget

/-- A uniform arithmetic refinement of the upper-half estimate for r ≥ 7. -/
theorem upperHalfPrimeWeightCount {r m : ℕ} (hr : 7 ≤ r) (A : Finset ℕ)
    (sub : A ⊆ Finset.Icc 1 ((r+1)*m)) (adm : Admissible r A) :
    (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
      r*m+(Finset.Ioc (r*m) ((r+1)*m) ∩ A).card+
        (r+1)*(primeWeightCount r ((r+1)/2)+4) :=
  upperHalfOfPrimeWeightBudget hr (primeWeightCount_budget _ _) A sub adm

end OMA.Erdos13Upper.Sharp





/-!
# Counting distinct primes along upper-half deletions when m = 1

The conditional input `LeastPointStep` concerns only suffixes with at least
three elements. It asks for a divisor of the minimum such that the rest of
the suffix lies in one nonzero residue class modulo that divisor. No prime,
exponent, distinctness, or product bounds are assumed at that step.
-/

namespace Erdos13UpperSharp.DeletionCount

open Finset
open scoped BigOperators
open OMA.Erdos13Upper.Sharp

/-- A subset closed upwards inside its ambient set. -/
def IsSuffix (T S : Finset ℕ) : Prop :=
  T ⊆ S ∧ ∀ x ∈ T, ∀ y ∈ S, x ≤ y → y ∈ T

def LeastPointStep (S : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, IsSuffix T S → 3 ≤ T.card →
    ∀ a ∈ T, (∀ x ∈ T, a ≤ x) →
      ∃ q : ℕ, q ∣ a ∧
        (∀ x ∈ T.erase a, ∀ y ∈ T.erase a, Nat.ModEq q x y) ∧
        (∀ x ∈ T.erase a, ¬q ∣ x)

/-- For every recorded prime a specific power divides the accumulated lcm
but divides none of the current points. The power can vary with the prime. -/
structure Ledger (T U : Finset ℕ) (L : ℕ) : Prop where
  prime : ∀ p ∈ U, Nat.Prime p
  product_dvd : (∏ p ∈ U, p) ∣ L
  congruent : ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq L x y
  excluded : ∀ p ∈ U, ∃ e : ℕ, p^e ∣ L ∧ ∀ x ∈ T, ¬p^e ∣ x

theorem erase_min_suffix {T S : Finset ℕ} {a : ℕ}
    (suf : IsSuffix T S) (minimum : ∀ x ∈ T, a ≤ x) :
    IsSuffix (T.erase a) S := by
  classical
  refine ⟨fun _ h => suf.1 (mem_erase.mp h).2, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxa, hxT⟩ := mem_erase.mp hx
  have hax := minimum x hxT
  exact mem_erase.mpr ⟨by omega, suf.2 x hxT y hy hxy⟩

/-- One deletion adds a previously unused prime, preserves every previous
exclusion on the tail, and multiplies the prime product by the new prime. -/
theorem extend_ledger {T U : Finset ℕ} {a L q : ℕ}
    (old : Ledger T U L) (ha : a ∈ T) (hne : (T.erase a).Nonempty)
    (hqa : q ∣ a)
    (single : ∀ x ∈ T.erase a, ∀ y ∈ T.erase a, Nat.ModEq q x y)
    (avoids : ∀ x ∈ T.erase a, ¬q ∣ x) :
    ∃ p : ℕ, p ∉ U ∧ Ledger (T.erase a) (insert p U) (Nat.lcm L q) := by
  classical
  have prior (x : ℕ) (hx : x ∈ T.erase a) : Nat.ModEq L a x :=
    old.congruent a ha x (mem_erase.mp hx).2
  obtain ⟨p, e, hp, power, freshPower, miss, gain⟩ :=
    deletion_prime_for_tail (T.erase a) hne hqa prior single avoids
  have fresh : p ∉ U := by
    intro hpU
    obtain ⟨d, stored, absent⟩ := old.excluded p hpU
    exact (distinct_deletion_primes stored (absent a ha) power hqa freshPower) rfl
  refine ⟨p, fresh, ?_⟩
  constructor
  · intro v hv
    rcases mem_insert.mp hv with h | h
    · simpa [h] using hp
    · exact old.prime v h
  · rw [prod_insert fresh]
    exact (Nat.mul_dvd_mul_left p old.product_dvd).trans gain
  · intro x hx y hy
    exact Nat.mod_lcm (old.congruent x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
      (single x hx y hy)
  · intro v hv
    rcases mem_insert.mp hv with h | h
    · subst v
      exact ⟨e, power.trans (Nat.dvd_lcm_right L q), miss⟩
    · obtain ⟨d, stored, absent⟩ := old.excluded v h
      exact ⟨d, stored.trans (Nat.dvd_lcm_left L q), fun x hx => absent x (mem_erase.mp hx).2⟩

/-- The final two (or more) distinct points force the prime product to divide
a positive difference in the upper half. This also proves the bound without
having to assume separately that the lcm is positive. -/
theorem terminal_bound {r L : ℕ} {T U : Finset ℕ}
    (interval : T ⊆ Ioc ((r+1)/2) (r+1))
    (two : 2 ≤ T.card) (ledger : Ledger T U L) :
    (∏ p ∈ U, p) ≤ r/2 := by
  classical
  have ordered (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) (hxy : x < y) :
      (∏ p ∈ U, p) ≤ r/2 := by
    have hd := (ledger.congruent x hx y hy).dvd'
    have hprod := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (ledger.product_dvd.trans hd)
    have lo := (mem_Ioc.mp (interval hx)).1
    have hi := (mem_Ioc.mp (interval hy)).2
    omega
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  rcases lt_or_gt_of_ne hne with xy | yx
  · exact ordered x hx y hy xy
  · exact ordered y hy x hx yx

/-- Remove exactly `n` minima while retaining two terminal points and the
full prime-power ledger. The cardinality identity counts new primes. -/
theorem descend {r : ℕ} {S : Finset ℕ} (interval : S ⊆ Ioc ((r+1)/2) (r+1))
    (step : LeastPointStep S) (n : ℕ) :
    ∀ (T U : Finset ℕ) (L : ℕ), IsSuffix T S → T.card = n+2 → Ledger T U L →
      ∃ (P F : Finset ℕ) (K : ℕ), U ⊆ P ∧ P.card = U.card+n ∧
        F ⊆ T ∧ F.card = 2 ∧ Ledger F P K ∧ (∏ p ∈ P, p) ≤ r/2 := by
  classical
  induction n with
  | zero =>
    intro T U L suf count old
    have two : T.card = 2 := by omega
    exact ⟨U, T, L, fun _ h => h, by simp, fun _ h => h, two, old,
      terminal_bound (fun _ hx => interval (suf.1 hx)) (by omega) old⟩
  | succ n ih =>
    intro T U L suf count old
    have hn : T.Nonempty := card_pos.mp (by omega)
    let a := T.min' hn
    have ha : a ∈ T := min'_mem T hn
    have minimum (x : ℕ) (hx : x ∈ T) : a ≤ x := min'_le T x hx
    obtain ⟨q, hqa, single, avoids⟩ := step T suf (by omega) a ha minimum
    have smaller : (T.erase a).card = n+2 := by
      rw [card_erase_of_mem ha]
      omega
    have rest : (T.erase a).Nonempty := card_pos.mp (by omega)
    obtain ⟨p, fresh, nextLedger⟩ := extend_ledger old ha rest hqa single avoids
    obtain ⟨P, F, K, includes, size, finalSub, finalSize, finalLedger, bound⟩ :=
      ih (T.erase a) (insert p U) (Nat.lcm L q) (erase_min_suffix suf minimum) smaller nextLedger
    refine ⟨P, F, K, fun _ h => includes (mem_insert_of_mem h), ?_,
      fun _ h => (mem_erase.mp (finalSub h)).2, finalSize, finalLedger, bound⟩
    rw [card_insert_of_notMem fresh] at size
    omega

/-- In the upper half at `m = 1`, the obstruction at each minimum forces
exactly `S.card - 2` distinct primes whose product is at most `r / 2`. -/
theorem exists_prime_set {r : ℕ} (hr : 2 ≤ r) (S : Finset ℕ)
    (interval : S ⊆ Ioc ((r+1)/2) (r+1)) (step : LeastPointStep S) :
    ∃ P : Finset ℕ, P.card = S.card-2 ∧ (∀ p ∈ P, Nat.Prime p) ∧
      (∏ p ∈ P, p) ≤ r/2 := by
  classical
  by_cases large : 2 ≤ S.card
  · have initial : Ledger S ∅ 1 := by
      constructor
      · simp
      · simp
      · intro x hx y hy
        exact Nat.modEq_one
      · simp
    have suffix : IsSuffix S S := ⟨fun _ h => h, fun _ _ _ h _ => h⟩
    obtain ⟨P, F, K, _, size, _, _, retained, bound⟩ :=
      descend interval step (S.card-2) S ∅ 1 suffix (by omega) initial
    exact ⟨P, by simpa using size, retained.prime, bound⟩
  · refine ⟨∅, ?_, by simp, ?_⟩
    · simp only [card_empty]
      omega
    · simp only [prod_empty]
      omega

end Erdos13UpperSharp.DeletionCount






/-! Exact upper-half cardinality and discrepancy for r = 649 and m = 1.
`OneBlockObstruction` denotes the module containing
`OMA.Erdos13Upper.m_one_obstruction`. -/

namespace Erdos13UpperSharp.DeletionCount

open Finset
open scoped BigOperators

theorem step_of_admissible {r : ℕ} (hr : 0 < r) {S : Finset ℕ}
    (interval : S ⊆ Ioc ((r+1)/2) (r+1)) (admissible : OMA.Erdos13Upper.Admissible r S) :
    LeastPointStep S := by
  intro T suffix three a ha least
  have tail : (T.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have free : OMA.Erdos13Upper.Admissible r T :=
    fun x hx b hb less => admissible x (suffix.1 hx) b (fun i => suffix.1 (hb i)) less
  obtain ⟨q, _, hqa, avoids, single⟩ :=
    OMA.Erdos13Upper.m_one_obstruction hr (fun _ hx => interval (suffix.1 hx)) free a ha least tail
  exact ⟨q, hqa, single, avoids⟩

private theorem exceptional_weight (P : Finset ℕ) (j b : ℕ) (hb : 1 ≤ b) :
    (∏ p ∈ P, if p=j then b else 1) ≤ b := by
  classical
  by_cases hj : j ∈ P
  · calc
      _ = (if j=j then b else 1) := Finset.prod_eq_single j
        (fun p _ hp => if_neg hp) (fun h => (h hj).elim)
      _ ≤ b := by simp
  · have h : (∏ p ∈ P, if p=j then b else 1) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      exact if_neg (fun eq : p = j => hj (eq ▸ hp))
    rwa [h]

/-- The factors 2 and 3 are the only exceptions to p ≥ 5. Multiplying their
weights by 3 and 2 respectively gives 5^|P| ≤ 6 prod(P). -/
theorem prime_card_le_four {P : Finset ℕ} (primes : ∀ p ∈ P, Nat.Prime p)
    (small : (∏ p ∈ P, p) ≤ 324) : P.card ≤ 4 := by
  classical
  have wt (p : ℕ) (hpp : p ∈ P) :
      5 ≤ (if p=2 then 3 else 1)*(if p=3 then 2 else 1)*p := by
    have hp := primes p hpp
    by_cases a : p=2
    · simp [a]
    by_cases b : p=3
    · simp [b]
    simp only [if_neg a, if_neg b, Nat.one_mul]
    by_contra h
    have cases : p=0 ∨ p=1 ∨ p=4 := by omega
    rcases cases with eq | eq | eq <;> subst p <;> norm_num at hp
  have total :
      5^P.card ≤ (∏ p ∈ P, if p=2 then 3 else 1)*(∏ p ∈ P, if p=3 then 2 else 1)*(∏ p ∈ P,p) := by
    calc
      5^P.card = ∏ _p ∈ P, (5:ℕ) := by simp
      _ ≤ ∏ p ∈ P, (if p=2 then 3 else 1)*(if p=3 then 2 else 1)*p :=
        Finset.prod_le_prod' wt
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have cheap := Nat.mul_le_mul (exceptional_weight P 2 3 (by decide)) (exceptional_weight P 3 2 (by decide))
  have bound := total.trans (Nat.mul_le_mul cheap small)
  by_contra h
  have enough : 5 ≤ P.card := by omega
  have grow : (5:ℕ)^5 ≤ 5^P.card := Nat.pow_le_pow_right (by decide) enough
  norm_num at grow bound
  omega

theorem upper_half_at_649 {S : Finset ℕ}
    (interval : S ⊆ Ioc 325 650) (free : OMA.Erdos13Upper.Admissible 649 S) : S.card ≤ 6 := by
  have exactInterval : S ⊆ Ioc ((649+1)/2) (649+1) := by simpa using interval
  obtain ⟨P, size, primes, small⟩ :=
    exists_prime_set (r := 649) (by decide) S exactInterval
      (step_of_admissible (by decide) exactInterval free)
  have cap := prime_card_le_four primes (by simpa using small)
  omega

def sixWitness : Finset ℕ := {362, 363, 365, 371, 401, 611}

theorem sixWitness_free : OMA.Erdos13Upper.Admissible 649 sixWitness := by
  intro a ha b hb hg hd
  have block (p c : ℕ) (dp : p ∣ a)
      (nonzero : (649 : ZMod p)*(c : ZMod p) ≠ 0)
      (residue : ∀ x ∈ sixWitness, a < x → (x : ZMod p) = c) : False := by
    have z := (ZMod.natCast_eq_zero_iff (∑ i, b i) p).mpr (dp.trans hd)
    have total : ((∑ i, b i : ℕ) : ZMod p) = (649 : ZMod p)*c := by
      rw [Nat.cast_sum]
      calc
        _ = ∑ _ : Fin 649, (c : ZMod p) := Finset.sum_congr rfl (fun i _ => residue (b i) (hb i) (hg i))
        _ = _ := by simp [nsmul_eq_mul]
    exact nonzero (total.symm.trans z)
  simp only [sixWitness, mem_insert, mem_singleton] at ha
  rcases ha with h | h | h | h | h | h <;> subst a
  · apply block 2 1 (by decide) (by decide)
    intro x hx above
    simp only [sixWitness, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> subst x <;> first | omega | decide
  · apply block 3 2 (by decide) (by decide)
    intro x hx above
    simp only [sixWitness, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> subst x <;> first | omega | decide
  · apply block 5 1 (by decide) (by decide)
    intro x hx above
    simp only [sixWitness, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> subst x <;> first | omega | decide
  · apply block 7 2 (by decide) (by decide)
    intro x hx above
    simp only [sixWitness, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> subst x <;> first | omega | decide
  · apply block 401 210 (by decide) (by decide)
    intro x hx above
    simp only [sixWitness, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> subst x <;> first | omega | decide
  · have h := hb 0
    have larger := hg 0
    simp only [sixWitness, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h | h <;> omega

theorem sixWitness_interval : sixWitness ⊆ Ioc 325 650 := by decide

theorem sixWitness_card : sixWitness.card = 6 := by decide

theorem sixWitness_top : (Ioc 649 650 ∩ sixWitness).card = 0 := by decide

/-- The maximal positive discrepancy in the target at m=1 is exactly 3251. -/
theorem maximum_discrepancy_649 :
    IsGreatest {d : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 650 ∧ OMA.Erdos13Upper.Admissible 649 A ∧
      d = 650*(A.filter (fun x => 650 < 2*x)).card - (649+(Ioc 649 650 ∩ A).card)} 3251 := by
  constructor
  · refine ⟨sixWitness, ?_, sixWitness_free, ?_⟩
    · intro x hx
      obtain ⟨lo, hi⟩ := mem_Ioc.mp (sixWitness_interval hx)
      exact mem_Icc.mpr ⟨by omega, hi⟩
    · decide
  · rintro d ⟨A, sub, free, rfl⟩
    let S := A.filter (fun x => 650 < 2*x)
    have ins : S ⊆ Ioc 325 650 := by
      intro x hx
      obtain ⟨hm, hh⟩ := mem_filter.mp hx
      have top := (mem_Icc.mp (sub hm)).2
      exact mem_Ioc.mpr ⟨by omega, top⟩
    have side : OMA.Erdos13Upper.Admissible 649 S :=
      fun a ha b hb hg => free a (mem_filter.mp ha).1 b (fun i => (mem_filter.mp (hb i)).1) hg
    have cap := upper_half_at_649 ins side
    change 650*S.card - (649+(Ioc 649 650 ∩ A).card) ≤ 3251
    omega

end Erdos13UpperSharp.DeletionCount


/-! A Chinese remainder construction for the complementary prime-weight
lower estimate. The counting corollary uses SharpOptimalBudgetDelta. -/

namespace OMA.Erdos13Upper.Sharp

open Finset
open scoped BigOperators

private theorem blockRepresentative (P base z : ℕ) (pos : 0 < P) :
    Nat.ModEq P (base + ((z+P-base%P)%P)) z := by
  have hmod := Nat.mod_lt base pos
  have shift : base%P+(z+P-base%P) = z+P := by omega
  calc
    base + ((z+P-base%P)%P) ≡ base%P + ((z+P-base%P)%P) [MOD P] :=
      (Nat.mod_modEq base P).symm.add_right _
    _ ≡ base%P+(z+P-base%P) [MOD P] := (Nat.mod_modEq _ P).add_left _
    _ ≡ z [MOD P] := by rw [shift]; simp [Nat.ModEq, Nat.add_mod]

private theorem sumOfOnesMod {q r : ℕ} (b : Fin r → ℕ)
    (one : ∀ i, Nat.ModEq q (b i) 1) : Nat.ModEq q (∑ i, b i) r := by
  classical
  have step (s : Finset (Fin r)) : Nat.ModEq q (∑ i ∈ s, b i) s.card := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      simpa only [Nat.add_comm 1 s.card] using (one i).add ih
  simpa only [Finset.card_univ, Fintype.card_fin] using step Finset.univ

/-- Every family of distinct primes whose exceptional powers fit in the
upper half at m=1 has one simultaneously admissible representative per prime. -/
theorem weightedCRTSet {r : ℕ} (hr : 0 < r) (B : Finset ℕ)
    (primes : ∀ p ∈ B, Nat.Prime p)
    (fits : (∏ p ∈ B, p ^ (r.factorization p + 1)) ≤ r/2) :
    ∃ A : Finset ℕ, A.card = B.card ∧
      (∀ a ∈ A, r+1 < 2*a ∧ a ≤ r) ∧ Admissible r A := by
  classical
  let w : ℕ → ℕ := fun p => p ^ (r.factorization p + 1)
  let P := ∏ p ∈ B, w p
  let base := r-P+1
  have wpos (p : ℕ) (hp : p ∈ B) : 0 < w p := Nat.pow_pos (primes p hp).pos
  have wtwo (p : ℕ) (hp : p ∈ B) : 2 ≤ w p := calc
    2 ≤ p := (primes p hp).two_le
    _ = 1*p := by simp
    _ ≤ p ^ (r.factorization p)*p := Nat.mul_le_mul_right p (Nat.pow_pos (primes p hp).pos)
    _ = w p := by simp [w, pow_succ]
  have pos : 0 < P := Finset.prod_pos wpos
  have size : P ≤ r/2 := fits
  have cop : (B : Set ℕ).Pairwise (Function.onFun Nat.Coprime w) := by
    intro p hp j hj different
    exact (((Nat.coprime_primes (primes p hp) (primes j hj)).2 different).pow_left _).pow_right _
  let profile (p j : ℕ) : ℕ := if p = j then 0 else 1
  let crt (p : ℕ) := Nat.chineseRemainderOfFinset (profile p) w B
    (fun j hj => Nat.ne_of_gt (wpos j hj)) cop
  let x (p : ℕ) := base + ((((crt p : ℕ) + P - base%P))%P)
  have classOf (p j : ℕ) (hj : j ∈ B) : Nat.ModEq (w j) (x p) (profile p j) :=
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem w hj)
      (blockRepresentative P base (crt p : ℕ) pos)).trans ((crt p).property j hj)
  have zero (p : ℕ) (hp : p ∈ B) : w p ∣ x p :=
    Nat.modEq_zero_iff_dvd.mp (by simpa [profile] using classOf p p hp)
  have other (p j : ℕ) (hj : j ∈ B) (different : p ≠ j) : Nat.ModEq (w j) (x p) 1 := by
    simpa [profile, different] using classOf p j hj
  have inject : Set.InjOn x (B : Set ℕ) := by
    intro p hp j hj heq
    by_contra hne
    have hx : Nat.ModEq (w j) (x p) 0 := heq ▸ Nat.modEq_zero_iff_dvd.mpr (zero j hj)
    have contradiction := hx.symm.trans (other p j hj hne)
    have h1 : 1 < w j := wtwo j hj
    change 0 % w j = 1 % w j at contradiction
    rw [Nat.zero_mod, Nat.mod_eq_of_lt h1] at contradiction
    omega
  refine ⟨B.image x, Finset.card_image_of_injOn inject, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    have hrem : ((crt p : ℕ)+P-base%P)%P < P := Nat.mod_lt _ pos
    dsimp only [x, base] at *
    omega
  · intro a ha b hb hlt divides
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have each (i : Fin r) : Nat.ModEq (w p) (b i) 1 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hb i)
      have different : j ≠ p := by
        rintro rfl
        exact (Nat.ne_of_lt (hlt i)) hj
      rw [← hj]
      exact other j p hp different
    have divisible : w p ∣ ∑ i, b i := (zero p hp).trans divides
    have in_r : w p ∣ r := Nat.modEq_zero_iff_dvd.mp
      ((sumOfOnesMod b each).symm.trans (Nat.modEq_zero_iff_dvd.mpr divisible))
    have impossible := ((primes p hp).pow_dvd_iff_le_factorization (Nat.ne_of_gt hr)).1 in_r
    omega

/-- Any constant valid at m=1 already charges for every prime weight in the
optimal arithmetic packing. -/
theorem primeWeightCountLower {r C : ℕ} (hr : 0 < r)
    (upper : ∀ A : Finset ℕ, (∀ a ∈ A, r+1 < 2*a ∧ a ≤ r) →
      Admissible r A → (r+1)*A.card ≤ r+C) :
    (r+1)*primeWeightCount r (r/2) ≤ r+C := by
  have pos : 0 < r+1 := by omega
  have budget : PrimeWeightBudget r (r/2) ((r+C)/(r+1)) := by
    intro B primes fits
    obtain ⟨A, card, inside, adm⟩ := weightedCRTSet hr B primes fits
    have bound := upper A inside adm
    rw [card] at bound
    exact (Nat.le_div_iff_mul_le pos).2 (by simpa only [Nat.mul_comm B.card (r+1)] using bound)
  have bound := (Nat.le_div_iff_mul_le pos).1 (primeWeightCount_le budget)
  simpa only [Nat.mul_comm (primeWeightCount r (r/2)) (r+1)] using bound

end OMA.Erdos13Upper.Sharp


#print axioms OMA.Erdos13Upper.Sharp.upperHalfPrimeWeightCount
#print axioms OMA.Erdos13Upper.Sharp.primeWeightCountLower

#print axioms Erdos13UpperSharp.DeletionCount.maximum_discrepancy_649

/-! The optimal constants for arbitrary m and for the special case m=1.
Append after SharpCRTLowerDelta and the canonical upper estimate. -/

namespace OMA.Erdos13Upper.Sharp

open Finset
open scoped BigOperators

def ValidUpperConstant (r C : ℕ) : Prop :=
  ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → Admissible r A →
    (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
      r*m+(Ioc (r*m) ((r+1)*m) ∩ A).card+C

/-- The m=1 test on admissible upper-half sets missing the single top point. -/
def ValidCRTConstant (r C : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Ioc ((r+1)/2) r → Admissible r A → (r+1)*A.card ≤ r+C

/-- The original weighted inequality restricted only by m=1. -/
def ValidOneConstant (r C : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 ((r+1)*1) → Admissible r A →
    (r+1)*(A.filter (fun x => (r+1)*1 < 2*x)).card ≤
      r*1+(Ioc (r*1) ((r+1)*1) ∩ A).card+C

theorem ValidUpperConstant.atOne {r C : ℕ} (v : ValidUpperConstant r C) :
    ValidOneConstant r C := v 1

theorem ValidOneConstant.atCRT {r C : ℕ} (v : ValidOneConstant r C) :
    ValidCRTConstant r C := by
  classical
  intro A inside adm
  have within : A ⊆ Icc 1 ((r+1)*1) := by
    intro x hx
    obtain ⟨lo, hi⟩ := mem_Ioc.mp (inside hx)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h := v A within adm
  simp only [Nat.mul_one] at h
  have all : A.filter (fun x => r+1 < 2*x) = A := by
    apply Finset.filter_true_of_mem
    intro x hx
    have lo := (mem_Ioc.mp (inside hx)).1
    omega
  have empty : Ioc r (r+1) ∩ A = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨ht, ha⟩ := mem_inter.mp hx
      exact False.elim ((Nat.not_lt_of_ge (mem_Ioc.mp (inside ha)).2) (mem_Ioc.mp ht).1)
    · simp
  simpa only [all, empty, card_empty, Nat.add_zero] using h

theorem ValidUpperConstant.atCRT {r C : ℕ} (v : ValidUpperConstant r C) :
    ValidCRTConstant r C := v.atOne.atCRT

/-- Increasing the packing threshold by at most one adds at most one prime. -/
theorem primeWeightCount_le_add_one {r X Y : ℕ} (h : Y ≤ X+1) :
    primeWeightCount r Y ≤ primeWeightCount r X+1 := by
  classical
  apply primeWeightCount_le
  intro B primes fits
  by_cases hn : B.Nonempty
  · obtain ⟨p, hp⟩ := hn
    let w (j : ℕ) := j ^ (r.factorization j + 1)
    let T := B.erase p
    have large : 2 ≤ w p := calc
      2 ≤ p := (primes p hp).two_le
      _ = 1*p := by simp
      _ ≤ p ^ (r.factorization p)*p := Nat.mul_le_mul_right p (Nat.pow_pos (primes p hp).pos)
      _ = w p := by
        change _ = p ^ (r.factorization p + 1)
        rw [pow_succ]
    have twice := Nat.mul_le_mul_right (∏ j ∈ T, w j) large
    have disk : w p*(∏ j ∈ T, w j) ≤ Y :=
      (Finset.mul_prod_erase B w hp).le.trans fits
    have small : (∏ j ∈ T, w j) ≤ X := by omega
    have bound := primeWeightCount_budget r X T (fun j hj =>
      primes j (Finset.mem_of_mem_erase hj)) small
    have count : T.card+1 = B.card := Finset.card_erase_add_one hp
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

private theorem global_exists {r : ℕ} (hr : 7 ≤ r) : ∃ C, ValidUpperConstant r C :=
  ⟨(r+1)*(primeWeightCount r ((r+1)/2)+4), fun _ A => upperHalfPrimeWeightCount hr A⟩

private theorem crt_exists {r : ℕ} (hr : 7 ≤ r) : ∃ C, ValidCRTConstant r C := by
  obtain ⟨C, hC⟩ := global_exists hr
  exact ⟨C, hC.atCRT⟩

private theorem one_exists {r : ℕ} (hr : 7 ≤ r) : ∃ C, ValidOneConstant r C := by
  obtain ⟨C, hC⟩ := global_exists hr
  exact ⟨C, hC.atOne⟩

noncomputable def optimalUpperConstant (r : ℕ) (hr : 7 ≤ r) : ℕ := by
  classical
  exact Nat.find (global_exists hr)

noncomputable def optimalCRTConstant (r : ℕ) (hr : 7 ≤ r) : ℕ := by
  classical
  exact Nat.find (crt_exists hr)

noncomputable def optimalOneConstant (r : ℕ) (hr : 7 ≤ r) : ℕ := by
  classical
  exact Nat.find (one_exists hr)

/-- The global optimum lies within 6r+5 of the more restrictive m=1 CRT
test and hence also of the full m=1 optimum. -/
theorem optimalUpperArithmeticBounds (r : ℕ) (hr : 7 ≤ r) :
    (r+1)*primeWeightCount r (r/2) ≤ r+optimalCRTConstant r hr ∧
    optimalCRTConstant r hr ≤ optimalUpperConstant r hr ∧
    optimalUpperConstant r hr ≤ (r+1)*(primeWeightCount r ((r+1)/2)+4) ∧
    optimalUpperConstant r hr ≤ optimalCRTConstant r hr + 6*r+5 := by
  classical
  have gc : ValidUpperConstant r (optimalUpperConstant r hr) :=
    Nat.find_spec (global_exists hr)
  have oc : ValidCRTConstant r (optimalCRTConstant r hr) :=
    Nat.find_spec (crt_exists hr)
  have low : (r+1)*primeWeightCount r (r/2) ≤ r+optimalCRTConstant r hr := by
    first
    | exact primeWeightCountLower (by omega : 0 < r) oc
    | apply primeWeightCountLower (by omega : 0 < r)
      intro A inside adm
      apply oc A ?_ adm
      intro x hx
      obtain ⟨lo, hi⟩ := inside x hx
      exact Finset.mem_Ioc.mpr ⟨by omega, hi⟩
  have mid : optimalCRTConstant r hr ≤ optimalUpperConstant r hr :=
    Nat.find_min' (crt_exists hr) gc.atCRT
  have global : optimalUpperConstant r hr ≤ (r+1)*(primeWeightCount r ((r+1)/2)+4) :=
    Nat.find_min' (global_exists hr) (fun _ A => upperHalfPrimeWeightCount hr A)
  have step := primeWeightCount_le_add_one (r := r) (X := r/2) (Y := (r+1)/2) (by omega)
  have scaled := Nat.mul_le_mul_left (r+1) step
  exact ⟨low, mid, global, by nlinarith only [low, global, scaled]⟩

/-- The finite bounds for the actual optimum among all m=1 witnesses and
the optimum among all interval lengths. -/
theorem optimalUpperBoundsAtMOne (r : ℕ) (hr : 7 ≤ r) :
    (r+1)*primeWeightCount r (r/2) ≤ r+optimalOneConstant r hr ∧
    optimalOneConstant r hr ≤ optimalUpperConstant r hr ∧
    optimalUpperConstant r hr ≤ (r+1)*(primeWeightCount r ((r+1)/2)+4) ∧
    optimalUpperConstant r hr ≤ optimalOneConstant r hr + 6*r+5 := by
  classical
  have one : ValidOneConstant r (optimalOneConstant r hr) := Nat.find_spec (one_exists hr)
  have global : ValidUpperConstant r (optimalUpperConstant r hr) := Nat.find_spec (global_exists hr)
  have crt_le : optimalCRTConstant r hr ≤ optimalOneConstant r hr :=
    Nat.find_min' (crt_exists hr) one.atCRT
  have one_le : optimalOneConstant r hr ≤ optimalUpperConstant r hr :=
    Nat.find_min' (one_exists hr) global.atOne
  obtain ⟨lo, _, hi, gap⟩ := optimalUpperArithmeticBounds r hr
  exact ⟨by omega, one_le, hi, by omega⟩

end OMA.Erdos13Upper.Sharp


#print axioms OMA.Erdos13Upper.Sharp.optimalUpperBoundsAtMOne

namespace OMA.Erdos13Upper.Sharp
open Finset
private theorem common_of_index_le_r {q r : ℕ} (T : Finset ℕ)
    (hq : q ≤ r) (count : r*(T.image (fun x => x%q)).card ≤ q+r-2)
    (hr : 0 < r) : ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y := by
  have hc : (T.image (fun x => x%q)).card ≤ 1 := by
    by_contra h
    have two : 2 ≤ (T.image (fun x => x%q)).card := by omega
    have twice := Nat.mul_le_mul_left r two
    rw [Nat.mul_two] at twice
    omega
  intro x hx y hy
  exact Finset.card_le_one.mp hc _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
private theorem mOneMarkedCard {r : ℕ} (hr : 0 < r) :
    ∀ S : Finset ℕ, ∀ (L : ℕ) (marks : Finset ℕ),
      S ⊆ Ioc ((r+1)/2) (r+1) → Admissible r S →
      PrimeDeletionState r L S marks → 0 < L → 2 ≤ S.card →
      S.card+marks.card ≤ primeWeightCount r (r/2)+2 := by
  classical
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro L marks interval adm st pos two
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hn
  have ha : a ∈ S := S.min'_mem hn
  have least : ∀ x ∈ S, a ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨y, hy, hya⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
  have ay : a < y := lt_of_le_of_ne (least y hy) hya.symm
  have lo := (Finset.mem_Ioc.mp (interval ha)).1
  have hi := (Finset.mem_Ioc.mp (interval hy)).2
  have sep := (st.common a ha y hy).add_le_of_lt ay
  have smallL : L ≤ r/2 := by omega
  have marked := primeWeightCount_budget r (r/2) marks st.primes ((st.product_le pos).trans smallL)
  by_cases pair : S.card ≤ 2
  · omega
  · let T := S.erase a
    have sub : T ⊆ S := Finset.erase_subset _ _
    have cardS : T.card+1 = S.card := Finset.card_erase_add_one ha
    have twoT : 2 ≤ T.card := by omega
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    have apos : 0 < a := by omega
    have free : ∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬a ∣ ∑ i, b i := by
      intro b hb
      apply adm a ha b
      · exact fun i => sub (hb i)
      · intro i
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp (hb i)
        exact lt_of_le_of_ne (least _ mem) ne.symm
    obtain ⟨q, h, qpos, _, period, avoid, count⟩ := repeatedSumObstruction T apos hne free
    have hqa : q ∣ a := ⟨h, period⟩
    have aq := Nat.le_of_dvd apos hqa
    have small : q ≤ r := by omega
    obtain ⟨p, fresh, next⟩ := st.advance (Nat.ne_of_gt hr) ha sub hne hqa
      (common_of_index_le_r T small count hr) avoid
    have nextInterval : T ⊆ Ioc ((r+1)/2) (r+1) := fun x hx => interval (sub hx)
    have admT : Admissible r T := fun x hx b hb hlt => adm x (sub hx) b (fun i => sub (hb i)) hlt
    have again := ih T (Finset.erase_ssubset ha) (Nat.lcm L q) (insert p marks)
      nextInterval admT next (Nat.lcm_pos pos qpos) twoT
    rw [Finset.card_insert_of_notMem fresh] at again
    omega
theorem mOneCardAtMostPrimeWeightCountAddTwo {r : ℕ} (hr : 0 < r) (S : Finset ℕ)
    (interval : S ⊆ Ioc ((r+1)/2) (r+1)) (adm : Admissible r S) :
    S.card ≤ primeWeightCount r (r/2)+2 := by
  by_cases two : 2 ≤ S.card
  · simpa only [Finset.card_empty, Nat.add_zero] using
      mOneMarkedCard hr S 1 ∅ interval adm (initial_prime_deletion_state r S) (by omega) two
  · omega
end OMA.Erdos13Upper.Sharp
#print axioms OMA.Erdos13Upper.Sharp.mOneCardAtMostPrimeWeightCountAddTwo
