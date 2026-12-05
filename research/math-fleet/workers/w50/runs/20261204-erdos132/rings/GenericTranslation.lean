import TemplateCrossRarity
import TranslationParabola
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Module.Torsion.Free

namespace Erdos132.GenericTranslation

open Finset
open Erdos132.TranslationParabola (Plane shift law measured distinguish avoid)
open Erdos132.TwoRingGeometry (spectrum crossSpectrum)
open Erdos132.TemplateCrossRarity (MatchingAt)
open OMA.S_erdos_132 (rareDistances)
open scoped Pointwise Classical

/-- Both templates may be arbitrary nonempty finite planar sets, including the origin. -/
noncomputable def displacements (A B : Finset Plane) : Finset Plane := B + (-A)

theorem offset_mem {A B : Finset Plane} {a b : Plane} (ha : a∈A) (hb : b∈B) :
    b-a ∈ displacements A B := by
  exact mem_add.mpr ⟨b,hb,-a,neg_mem_neg ha,(sub_eq_add_neg _ _).symm⟩

theorem offset_witness {A B : Finset Plane} {v : Plane} (hv : v∈displacements A B) :
    ∃ a∈A, ∃ b∈B, b-a=v := by
  obtain ⟨b,hb,w,hw,eq⟩ := mem_add.mp hv
  obtain ⟨a,ha,rfl⟩ := mem_neg.mp hw
  exact ⟨a,ha,b,hb,(sub_eq_add_neg _ _).trans eq⟩

/-- Cauchy–Davenport in the torsion-free additive Euclidean plane. -/
theorem offset_lower {A B : Finset Plane} (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card+B.card-1 ≤ (displacements A B).card := by
  classical
  letI : IsAddTorsionFree Plane := IsAddTorsionFree.of_isTorsionFree ℝ Plane
  have h : B.card+(-A).card-1 ≤ (B+(-A)).card := by
    first
    | exact cauchy_davenport_of_isAddTorsionFree hb ha.neg
    | exact cauchy_davenport_of_isTorsionFree hb ha.neg
  simpa only [displacements,card_neg,Nat.add_comm] using h

noncomputable def move (t : ℝ) : Plane ↪ Plane :=
  ⟨fun b => shift t+b,fun _ _ eq => add_left_cancel eq⟩

noncomputable def translated (t : ℝ) (B : Finset Plane) := B.map (move t)

noncomputable def staticValues (A B : Finset Plane) : Finset ℝ :=
  insert 0 ((spectrum A ∪ spectrum B).image (fun d => d^2))

noncomputable def bad (A B : Finset Plane) : Finset ℝ :=
  Erdos132.TranslationParabola.exceptions (displacements A B) (staticValues A B)

theorem physical_length (t : ℝ) (a b : Plane) :
    dist a (move t b) = ‖shift t+(b-a)‖ := by
  change dist a (shift t+b) = _
  rw [dist_comm,dist_eq_norm]
  congr 1 <;> abel

theorem norm_squared (t : ℝ) (v : Plane) : ‖shift t+v‖^2 = (law v).eval t := by
  simpa only [sub_zero,dist_zero_left] using measured (0 : Plane) v t

private theorem cross_witness {A B : Finset Plane} {t d : ℝ} (hit : d∈crossSpectrum A (translated t B)) :
    ∃ a∈A, ∃ b∈B, dist a (move t b)=d := by
  obtain ⟨⟨a,y⟩,ab,eq⟩ := mem_image.mp hit
  obtain ⟨ha,hy⟩ := mem_product.mp ab
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact ⟨a,ha,b,hb,eq⟩

theorem cross_image (A B : Finset Plane) (t : ℝ) :
    crossSpectrum A (translated t B)=(displacements A B).image (fun v => ‖shift t+v‖) := by
  classical
  ext d
  constructor
  · intro hit
    obtain ⟨a,ha,b,hb,eq⟩ := cross_witness hit
    exact mem_image.mpr ⟨b-a,offset_mem ha hb,(physical_length t a b).symm.trans eq⟩
  · intro hit
    obtain ⟨v,hv,eq⟩ := mem_image.mp hit
    obtain ⟨a,ha,b,hb,rfl⟩ := offset_witness hv
    exact mem_image.mpr ⟨(a,move t b),mem_product.mpr ⟨ha,mem_map.mpr ⟨b,hb,rfl⟩⟩,
      (physical_length t a b).trans eq⟩

theorem cross_card {A B : Finset Plane} {t : ℝ} (good : t∉bad A B) :
    (crossSpectrum A (translated t B)).card=(displacements A B).card := by
  classical
  rw [cross_image]
  apply card_image_of_injOn
  intro u hu v hv eq
  have h := congrArg (fun z : ℝ => z^2) eq
  change ‖shift t+u‖^2=‖shift t+v‖^2 at h
  rw [norm_squared,norm_squared] at h
  exact distinguish good hu hv h

theorem disjoint_sites {A B : Finset Plane} {t : ℝ} (good : t∉bad A B) :
    Disjoint A (translated t B) := by
  classical
  apply disjoint_left.mpr
  intro a ha moved
  obtain ⟨b,hb,eq⟩ := mem_map.mp moved
  have zero : dist a (shift t+b)=0 := dist_eq_zero.mpr eq.symm
  apply avoid good (offset_mem ha hb) (mem_insert_self 0 _)
  rw [←measured,zero] <;> norm_num

private theorem translated_internal {B : Finset Plane} {t d : ℝ} (hd : d∈spectrum (translated t B)) :
    d∈spectrum B := by
  obtain ⟨⟨y,z⟩,pair,distEq⟩ := mem_image.mp hd
  obtain ⟨hy,hz,ne⟩ := mem_offDiag.mp pair
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_map.mp hz
  have preserved : dist (move t b) (move t c) = dist b c := by
    change dist (shift t+b) (shift t+c) = _
    simp only [dist_eq_norm]
    congr 1 <;> abel
  exact mem_image.mpr ⟨(b,c),mem_offDiag.mpr ⟨hb,hc,fun eq => ne (congrArg (move t) eq)⟩,
    preserved.symm.trans distEq⟩

theorem disjoint_spectra {A B : Finset Plane} {t : ℝ} (good : t∉bad A B) :
    Disjoint (crossSpectrum A (translated t B)) (spectrum A ∪ spectrum (translated t B)) := by
  classical
  apply disjoint_left.mpr
  intro d cross internal
  obtain ⟨a,ha,b,hb,len⟩ := cross_witness cross
  have original : d∈spectrum A ∪ spectrum B := by
    rcases mem_union.mp internal with left|right
    · exact mem_union_left _ left
    · exact mem_union_right _ (translated_internal right)
  have hit : d^2∈staticValues A B := mem_insert_of_mem (mem_image.mpr ⟨d,original,rfl⟩)
  apply avoid good (offset_mem ha hb) hit
  exact (measured a b t).symm.trans (congrArg (fun x : ℝ => x^2) len)

theorem matching {A B : Finset Plane} {t : ℝ} (good : t∉bad A B) (d : ℝ) :
    MatchingAt A (translated t B) d := by
  constructor
  · intro a ha y hy z hz dy dz
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hz
    have eq := congrArg (fun e : ℝ => e^2) (dy.trans dz.symm)
    change (dist a (shift t+b))^2=(dist a (shift t+c))^2 at eq
    rw [measured,measured] at eq
    have v := distinguish good (offset_mem ha hb) (offset_mem ha hc) eq
    have bc : b=c := by simpa only [sub_add_cancel] using congrArg (fun u : Plane => u+a) v
    exact congrArg (move t) bc
  · intro y hy a ha c hc da dc
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have eq := congrArg (fun e : ℝ => e^2) (da.trans dc.symm)
    change (dist a (shift t+b))^2=(dist c (shift t+b))^2 at eq
    rw [measured,measured] at eq
    have v := distinguish good (offset_mem ha hb) (offset_mem hc hb) eq
    exact neg_injective (add_left_cancel (show b+(-a)=b+(-c) from (by simpa only [sub_eq_add_neg] using v)))

theorem all_cross_rare {A B : Finset Plane} {t : ℝ} (good : t∉bad A B) :
    crossSpectrum A (translated t B) ⊆ rareDistances (A∪translated t B) :=
  Erdos132.TemplateCrossRarity.cross_rare (disjoint_sites good) (disjoint_spectra good)
    (fun d _ _ => matching good d)

theorem offset_image (A B : Finset Plane) :
    displacements A B = (A×ˢB).image (fun e : Plane×Plane => e.2-e.1) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,b,hb,eq⟩ := offset_witness hv
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,eq⟩
  · intro hv
    obtain ⟨⟨a,b⟩,mem,eq⟩ := mem_image.mp hv
    obtain ⟨ha,hb⟩ := mem_product.mp mem
    exact eq ▸ offset_mem ha hb

theorem all_offsets_rare {A B : Finset Plane} {t : ℝ} (good : t∉bad A B) :
    (displacements A B).card ≤ (rareDistances (A∪translated t B)).card :=
  (cross_card good).symm.le.trans (card_le_card (all_cross_rare good))

theorem all_pairs_rare {A B : Finset Plane} {t : ℝ} (good : t∉bad A B)
    (inj : Set.InjOn (fun e : Plane×Plane => e.2-e.1) (↑(A×ˢB) : Set (Plane×Plane))) :
    A.card*B.card ≤ (rareDistances (A∪translated t B)).card := by
  have bound := all_offsets_rare good
  rw [offset_image,card_image_of_injOn inj,card_product] at bound
  exact bound

/-- Apart from finitely many positions on one universal parabola, the two
templates determine at least |A|+|B|−1 rare Euclidean distances. -/
theorem generic_translation {A B : Finset Plane} (ha : A.Nonempty) (hb : B.Nonempty)
    {t : ℝ} (good : t∉bad A B) : A.card+B.card-1 ≤ (rareDistances (A∪translated t B)).card :=
  (offset_lower ha hb).trans (all_offsets_rare good)

theorem union_minus_one {A B : Finset Plane} (ha : A.Nonempty) (hb : B.Nonempty)
    {t : ℝ} (good : t∉bad A B) :
    (A∪translated t B).card-1 ≤ (rareDistances (A∪translated t B)).card := by
  rw [card_union_of_disjoint (disjoint_sites good)]
  simpa only [translated,card_map] using generic_translation ha hb good

theorem all_but_finitely_many (A B : Finset Plane) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ E : Finset ℝ, ∀ t∉E, A.card+B.card-1 ≤ (rareDistances (A∪translated t B)).card :=
  ⟨bad A B,fun _ good => generic_translation ha hb good⟩

end Erdos132.GenericTranslation
#print axioms Erdos132.GenericTranslation.offset_mem
#print axioms Erdos132.GenericTranslation.offset_witness
#print axioms Erdos132.GenericTranslation.offset_lower
#print axioms Erdos132.GenericTranslation.physical_length
#print axioms Erdos132.GenericTranslation.norm_squared
#print axioms Erdos132.GenericTranslation.cross_image
#print axioms Erdos132.GenericTranslation.cross_card
#print axioms Erdos132.GenericTranslation.disjoint_sites
#print axioms Erdos132.GenericTranslation.disjoint_spectra
#print axioms Erdos132.GenericTranslation.matching
#print axioms Erdos132.GenericTranslation.all_cross_rare
#print axioms Erdos132.GenericTranslation.offset_image
#print axioms Erdos132.GenericTranslation.all_offsets_rare
#print axioms Erdos132.GenericTranslation.all_pairs_rare
#print axioms Erdos132.GenericTranslation.union_minus_one
#print axioms Erdos132.GenericTranslation.generic_translation
#print axioms Erdos132.GenericTranslation.all_but_finitely_many
