import TemplatePlacement
import TemplateCrossRarity
import PinInsertion

namespace Erdos132.GenericTemplateRarity

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.TemplateRotation (Good good_outside_ext)
open Erdos132.TemplatePlacement (site place card_place cross_dist)
open Erdos132.TemplateCrossRarity (MatchingAt)
open Erdos132.TwoRingGeometry (crossSpectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def radii (A B : Finset ℂ) : Finset ℝ :=
  (A.image (fun a => ‖a‖)) ∪ (B.image (fun b => ‖b‖))

theorem matching {A B : Finset ℂ} {u : ℂ} (g : Good A B u) (c : ℂ) (d : ℝ) :
    MatchingAt (place c 1 A) (place c u B) d := by
  constructor
  · intro a ha b hb e he first second
    exact TemplatePlacement.unique_right g c ha hb he (first.trans second.symm)
  · intro b hb a ha e he first second
    exact TemplatePlacement.unique_left g c ha he hb (first.trans second.symm)

private theorem on_radius (c u a : ℂ) (unit : ‖u‖=1) :
    dist (site c u a) (chart c) = ‖a‖ := by
  unfold site
  rw [chart.dist_map,dist_eq_norm,add_sub_cancel_left,norm_mul,unit,one_mul]

private theorem pin_subset (A B : Finset ℂ) (c u : ℂ) (unit : ‖u‖=1) :
    PinInsertion.pin (place c 1 A ∪ place c u B) (chart c) ⊆ radii A B := by
  intro d hd
  obtain ⟨x,hx,len⟩ := mem_image.mp hd
  rcases mem_union.mp hx with left|right
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp left
    exact mem_union_left _ (mem_image.mpr ⟨a,ha,(on_radius c 1 a (by simp)).symm.trans len⟩)
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp right
    exact mem_union_right _ (mem_image.mpr ⟨b,hb,(on_radius c u b unit).symm.trans len⟩)

/-- Two arbitrary nonempty templates avoiding the rotation center, with or
without the center subsequently adjoined. The exceptional phases are finite
and independent of the common translation. Every cross length is rare in both
configurations. Each admits at least as many such lengths as the larger template. -/
theorem generic (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0) :
    ∃ E : Finset ℂ, E.card ≤ TemplateRotation.eventBudget A B (radii A B) ∧ ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let X := place c 1 A
      let Y := place c u B
      let S := X ∪ Y
      crossSpectrum X Y ⊆ rareDistances S ∧
      crossSpectrum X Y ⊆ rareDistances (S ∪ {chart c}) ∧
      max A.card B.card ≤ (rareDistances S).card ∧
      max A.card B.card ≤ (rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,bound,regular⟩ := good_outside_ext A B (radii A B) ha hb
  refine ⟨E,bound,?_⟩
  intro u unit outside c
  obtain ⟨good,avoid⟩ := regular u unit outside
  let X := place c 1 A
  let Y := place c u B
  have disj : Disjoint X Y := TemplatePlacement.disjoint good c
  have sep := TemplatePlacement.separate unit good c
  have pairs (d : ℝ) (_ : d∈crossSpectrum X Y) (_ : 0<d) :
      MatchingAt X Y d := matching good c d
  have first := TemplateCrossRarity.cross_rare disj sep pairs
  have second : crossSpectrum X Y ⊆ rareDistances ((X ∪ Y) ∪ {chart c}) := by
    intro d hd
    have missing : d ∉ PinInsertion.pin (X∪Y) (chart c) := by
      intro pinned
      obtain ⟨⟨x,y⟩,edge,len⟩ := mem_image.mp hd
      obtain ⟨hx,hy⟩ := mem_product.mp edge
      obtain ⟨a,aA,rfl⟩ := mem_image.mp hx
      obtain ⟨b,bB,rfl⟩ := mem_image.mp hy
      exact avoid a aA b bB d (pin_subset A B c u unit pinned) ((cross_dist c u a b).symm.trans len)
    exact (mem_union.mp (PinInsertion.rare_subset (X∪Y) (chart c) (first hd))).resolve_right missing
  have xc : X.card = A.card := card_place c (by simp : ‖(1:ℂ)‖=1) A
  have yc : Y.card = B.card := card_place c unit B
  have xn : X.Nonempty := card_pos.mp (xc.symm ▸ card_pos.mpr nonA)
  have yn : Y.Nonempty := card_pos.mp (yc.symm ▸ card_pos.mpr nonB)
  have large := TemplateCrossRarity.max_card_le_crossSpectrum disj pairs xn yn
  rw [xc,yc] at large
  exact ⟨first,second,large.trans (card_le_card first),large.trans (card_le_card second)⟩

end Erdos132.GenericTemplateRarity
#print axioms Erdos132.GenericTemplateRarity.matching
#print axioms Erdos132.GenericTemplateRarity.generic
