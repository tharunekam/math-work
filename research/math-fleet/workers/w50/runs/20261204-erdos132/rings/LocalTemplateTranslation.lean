import GenericTranslation
import Mathlib.Order.Interval.Set.Infinite

namespace Erdos132.LocalTemplateTranslation

open Finset
open Erdos132.TranslationParabola (Plane shift)
open Erdos132.GenericTranslation (bad translated disjoint_sites disjoint_spectra cross_card
  all_cross_rare displacements offset_image)
open Erdos132.TwoRingGeometry (cross crossSpectrum spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- An injective real one-parameter family avoids any finite exceptional
set inside every positive interval adjacent to zero. -/
theorem avoid_interval {α : Type*} (f : ℝ → α) (inj : Function.Injective f) (E : Finset α)
    {δ : ℝ} (positive : 0<δ) : ∃ t : ℝ, 0<t ∧ t<δ ∧ f t∉E := by
  have large : (f '' Set.Ioo 0 δ).Infinite := (Set.infinite_image_iff inj.injOn).2 (Set.Ioo_infinite positive)
  obtain ⟨_,⟨t,inside,rfl⟩,outside⟩ := large.exists_notMem_finset E
  exact ⟨t,inside.1,inside.2,outside⟩

theorem shift_bound {t : ℝ} (pos : 0≤t) (small : t≤1) : ‖shift t‖≤2*t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*t)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change t^2+(t^2)^2≤(2*t)^2
  have h := mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr small)
    (show 0≤1+t by linarith))
  nlinarith only [h,sq_nonneg t]

theorem small_good_shift (A B : Finset Plane) {ε : ℝ} (positive : 0<ε) :
    ∃ t : ℝ, 0<t ∧ t∉bad A B ∧ ‖shift t‖<ε := by
  obtain ⟨t,ht,short,good⟩ := avoid_interval id Function.injective_id (bad A B)
    (lt_min zero_lt_one (half_pos positive))
  have cap := shift_bound ht.le (short.le.trans (min_le_left _ _))
  have bound := short.trans_le (min_le_right _ _)
  exact ⟨t,ht,good,by linarith⟩

/-- Arbitrarily small translations of one arbitrary nonempty template give
at least the number of sites minus one distinct rare distances. -/
theorem nearby_translation {A B : Finset Plane} (ha : A.Nonempty) (hb : B.Nonempty)
    {ε : ℝ} (positive : 0<ε) :
    ∃ t : ℝ, 0<t ∧ ‖shift t‖<ε ∧
      (A∪translated t B).card-1 ≤ (rareDistances (A∪translated t B)).card := by
  obtain ⟨t,ht,good,small⟩ := small_good_shift A B positive
  exact ⟨t,ht,small,Erdos132.GenericTranslation.union_minus_one ha hb good⟩

/-- Every cross pair determines a different length and contributes its sole
unordered occurrence in the entire configuration. -/
structure UniqueCrossLengths (A B : Finset Plane) : Prop where
  disjoint : Disjoint A B
  separate : Disjoint (crossSpectrum A B) (spectrum A ∪ spectrum B)
  distinct : Set.InjOn (fun e : Plane×Plane => dist e.1 e.2) (↑(A×ˢB) : Set (Plane×Plane))
  rare : crossSpectrum A B ⊆ rareDistances (A∪B)
  multiplicity_one : ∀ d∈crossSpectrum A B, pairMultiplicity (A∪B) d=1
  card : (crossSpectrum A B).card=A.card*B.card

private theorem unique_count {A B : Finset Plane} {d : ℝ} (hit : d∈crossSpectrum A B)
    (apart : Disjoint (crossSpectrum A B) (spectrum A∪spectrum B))
    (rare : d∈rareDistances (A∪B))
    (unique : Set.InjOn (fun e : Plane×Plane => dist e.1 e.2) (↑(A×ˢB) : Set (Plane×Plane))) :
    pairMultiplicity (A∪B) d = 1 := by
  classical
  have missing : d∉spectrum A∪spectrum B := disjoint_left.mp apart hit
  have cap : (cross A B d).card≤1 := by
    apply card_le_one.mpr
    intro e he f hf
    exact unique (mem_filter.mp he).1 (mem_filter.mp hf).1
      ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  have empty : (A.offDiag.filter (fun q => dist q.1 q.2=d))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    exact missing (mem_union_left _ (mem_image.mpr ⟨q,(mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  have zero : pairMultiplicity A d=0 := by
    change (A.offDiag.filter (fun q => dist q.1 q.2=d)).card/2=0
    simp [empty]
  have bound := Erdos132.TwoRingGeometry.multiplicity_le_outer_add_cross A B d
    (fun h => missing (mem_union_right _ h))
  rw [zero,Nat.zero_add] at bound
  exact Nat.le_antisymm (bound.trans cap) (mem_filter.mp rare).2.1

theorem certify {A B : Finset Plane} {t : ℝ} (good : t∉bad A B)
    (inj : Set.InjOn (fun e : Plane×Plane => e.2-e.1) (↑(A×ˢB) : Set (Plane×Plane))) :
    UniqueCrossLengths A (translated t B) := by
  classical
  have card : (crossSpectrum A (translated t B)).card=A.card*(translated t B).card := by
    rw [cross_card good,offset_image,card_image_of_injOn inj,card_product]
    simp [translated]
  have unique : Set.InjOn (fun e : Plane×Plane => dist e.1 e.2)
      (↑(A×ˢtranslated t B) : Set (Plane×Plane)) := by
    apply injOn_of_card_image_eq
    change (crossSpectrum A (translated t B)).card=(A×ˢtranslated t B).card
    simpa only [card_product] using card
  have apart := disjoint_spectra good
  have rare := all_cross_rare good
  exact ⟨disjoint_sites good,apart,unique,rare,fun d hd => unique_count hd apart (rare hd) unique,card⟩

end Erdos132.LocalTemplateTranslation
#print axioms Erdos132.LocalTemplateTranslation.avoid_interval
#print axioms Erdos132.LocalTemplateTranslation.shift_bound
#print axioms Erdos132.LocalTemplateTranslation.small_good_shift
#print axioms Erdos132.LocalTemplateTranslation.nearby_translation
#print axioms Erdos132.LocalTemplateTranslation.certify
