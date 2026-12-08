import FarTemplates
import Mathlib.Topology.MetricSpace.Isometry

namespace Erdos132.FarTemplatePlacement

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TemplateCircleBound (height diameter_le_height filter_dist_le_two)
open Erdos132.TwoRingGeometry (crossSpectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def span (A : Finset Plane) : ℝ := Metric.diam (A : Set Plane)

private theorem own {A : Finset Plane} {x y : Plane} (hx : x∈A) (hy : y∈A) :
    dist x y ≤ span A :=
  Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy

/-- Moving a template by any plane isometry preserves the two-site bound
on every sufficiently large test circle, including circles with arbitrary centers. -/
theorem moved_circle (A : Finset Plane) (e : Plane ≃ᵢ Plane) (o : Plane) (d : ℝ)
    (large : height A<d) :
    ((A.image e).filter (fun x => dist o x=d)).card ≤ 2 := by
  apply le_trans _ (filter_dist_le_two A (e.symm o) d large)
  apply card_le_card_of_injOn e.symm
  · intro x hx
    obtain ⟨xa,len⟩ := mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp xa
    have eq : dist (e.symm o) y = d := by
      rw [←e.dist_eq (e.symm o) y,e.apply_symm_apply,len]
    change e.symm (e y) ∈ A.filter (fun z => dist (e.symm o) z=d)
    rw [e.symm_apply_apply]
    exact mem_filter.mpr ⟨hy,eq⟩
  · exact e.symm.injective.injOn

/-- A threshold depending only on the two initial shapes suffices for every
pair of rigid placements, including arbitrary, independent rotations.
The two marked sites serve only to measure the separation. -/
theorem separated (A B : Finset Plane) (e f : Plane ≃ᵢ Plane) {a b : Plane}
    (aA : a∈A) (bB : b∈B)
    (apart : max (height A) (height B) + span A + span B < dist (e a) (f b)) :
    let X := A.image e
    let Y := B.image f
    let R := (rareDistances (X∪Y)).card
    crossSpectrum X Y ⊆ rareDistances (X∪Y) ∧ max A.card B.card ≤ 2*R ∧
      (5 ≤ A.card+B.card → 2 ≤ R) ∧ A.card+B.card ≤ 4*R := by
  let X := A.image e
  let Y := B.image f
  let H := max (height A) (height B)
  have hA : height A ≤ H := le_max_left _ _
  have hB : height B ≤ H := le_max_right _ _
  have hz : 0 ≤ H := (Metric.diam_nonneg (s:=(A:Set Plane))).trans ((diameter_le_height A).trans hA)
  have diam (S : Finset Plane) (g : Plane ≃ᵢ Plane) (hS : height S≤H) :
      ∀ x ∈ S.image g, ∀ y ∈ S.image g, dist x y ≤ H := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [g.dist_eq]
    exact (own hp hq).trans ((diameter_le_height S).trans hS)
  have far : ∀ x ∈ X, ∀ y ∈ Y, H<dist x y := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    have bound : dist (e a) (f b) ≤ dist (e a) (e p)+(dist (e p) (f q)+dist (f q) (f b)) :=
      (dist_triangle (e a) (e p) (f b)).trans
        (add_le_add (le_refl _) (dist_triangle (e p) (f q) (f b)))
    rw [e.dist_eq,f.dist_eq] at bound
    change H+span A+span B < dist (e a) (f b) at apart
    linarith [own aA hp,own hq bB]
  have thinA (o : Plane) (d : ℝ) (large : H<d) := moved_circle A e o d (hA.trans_lt large)
  have thinB (o : Plane) (d : ℝ) (large : H<d) := moved_circle B f o d (hB.trans_lt large)
  have xn : X.Nonempty := ⟨e a,mem_image.mpr ⟨a,aA,rfl⟩⟩
  have yn : Y.Nonempty := ⟨f b,mem_image.mpr ⟨b,bB,rfl⟩⟩
  have hit := FarTemplates.cross_rare hz (diam A e hA) (diam B f hB) thinA thinB far
  have counts := FarTemplates.cross_count xn yn thinA thinB far
  have bound := counts.trans (Nat.mul_le_mul_left 2 (card_le_card hit))
  have xc : X.card=A.card := card_image_of_injective _ e.injective
  have yc : Y.card=B.card := card_image_of_injective _ f.injective
  change max X.card Y.card ≤ 2*(rareDistances (X∪Y)).card at bound
  rw [xc,yc] at bound
  have aa := (le_max_left A.card B.card).trans bound
  have bb := (le_max_right A.card B.card).trans bound
  refine ⟨hit,bound,?_,?_⟩
  · change 5 ≤ A.card+B.card → 2 ≤ (rareDistances (X∪Y)).card
    omega
  · change A.card+B.card ≤ 4*(rareDistances (X∪Y)).card
    omega

end Erdos132.FarTemplatePlacement
#print axioms Erdos132.FarTemplatePlacement.moved_circle
#print axioms Erdos132.FarTemplatePlacement.separated
