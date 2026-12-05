import TemplateRotation
import RegularRingCoordinates

namespace Erdos132.TemplatePlacement
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.TwoRingGeometry (spectrum crossSpectrum)
open Erdos132.TemplateRotation (Good lengths)
open scoped Classical

noncomputable def site (c u z : ℂ) : Plane := chart (c+u*z)
noncomputable def place (c u : ℂ) (T : Finset ℂ) : Finset Plane := T.image (site c u)

theorem card_place (c : ℂ) {u : ℂ} (unit : ‖u‖=1) (A : Finset ℂ) :
    (place c u A).card = A.card := by
  have nz : u ≠ 0 := by intro h; simp [h] at unit
  apply card_image_of_injective
  intro x y h
  exact mul_left_cancel₀ nz (add_left_cancel (chart.injective h))

theorem cross_dist (c u a b : ℂ) :
    dist (site c 1 a) (site c u b) = ‖a-u*b‖ := by
  unfold site
  rw [chart.dist_map,dist_eq_norm,one_mul]
  congr 1
  ring

theorem own_dist (c u a b : ℂ) (unit : ‖u‖=1) :
    dist (site c u a) (site c u b) = ‖a-b‖ := by
  unfold site
  rw [chart.dist_map,dist_eq_norm,show c+u*a-(c+u*b)=u*(a-b) by ring,norm_mul,unit,one_mul]

private theorem own_length (c u : ℂ) (unit : ‖u‖=1) (T : Finset ℂ)
    {d : ℝ} (h : d∈spectrum (place c u T)) :
    d ∈ (T ×ˢ T).image (fun q => ‖q.1-q.2‖) := by
  obtain ⟨⟨x,y⟩,off,value⟩ := mem_image.mp h
  obtain ⟨xm,ym,_⟩ := mem_offDiag.mp off
  obtain ⟨a,aT,rfl⟩ := mem_image.mp xm
  obtain ⟨b,bT,rfl⟩ := mem_image.mp ym
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aT,bT⟩,(own_dist c u a b unit).symm.trans value⟩

theorem disjoint {A B : Finset ℂ} {u : ℂ} (good : Good A B u) (c : ℂ) :
    Disjoint (place c 1 A) (place c u B) := by
  apply disjoint_left.mpr
  intro x xA xB
  obtain ⟨a,aA,hx⟩ := mem_image.mp xA
  obtain ⟨b,bB,hy⟩ := mem_image.mp xB
  apply good.separate a aA b bB 0 (mem_insert_self _ _)
  rw [←cross_dist c u a b,hx,hy,dist_self]

theorem separate {A B : Finset ℂ} {u : ℂ} (unit : ‖u‖=1) (good : Good A B u) (c : ℂ) :
    Disjoint (crossSpectrum (place c 1 A) (place c u B))
      (spectrum (place c 1 A) ∪ spectrum (place c u B)) := by
  apply disjoint_left.mpr
  intro d hd inside
  obtain ⟨⟨x,y⟩,pair,len⟩ := mem_image.mp hd
  obtain ⟨xA,yB⟩ := mem_product.mp pair
  obtain ⟨a,aA,rfl⟩ := mem_image.mp xA
  obtain ⟨b,bB,rfl⟩ := mem_image.mp yB
  have forbidden : d ∈ lengths A B := by
    apply mem_insert_of_mem
    rcases mem_union.mp inside with own|own
    · exact mem_union_left _ (own_length c 1 (by simp) A own)
    · exact mem_union_right _ (own_length c u unit B own)
  exact good.separate a aA b bB d forbidden ((cross_dist c u a b).symm.trans len)

theorem unique_right {A B : Finset ℂ} {u : ℂ} (good : Good A B u) (c : ℂ)
    {x y z : Plane} (xA : x ∈ place c 1 A) (yB : y ∈ place c u B)
    (zB : z ∈ place c u B) (eq : dist x y=dist x z) : y=z := by
  obtain ⟨a,aA,rfl⟩ := mem_image.mp xA
  obtain ⟨b,bB,rfl⟩ := mem_image.mp yB
  obtain ⟨e,eB,rfl⟩ := mem_image.mp zB
  rw [cross_dist,cross_dist] at eq
  exact congrArg (site c u) (good.left a aA b bB e eB eq)

theorem unique_left {A B : Finset ℂ} {u : ℂ} (good : Good A B u) (c : ℂ)
    {x y z : Plane} (xA : x ∈ place c 1 A) (yA : y ∈ place c 1 A)
    (zB : z ∈ place c u B) (eq : dist x z=dist y z) : x=y := by
  obtain ⟨a,aA,rfl⟩ := mem_image.mp xA
  obtain ⟨e,eA,rfl⟩ := mem_image.mp yA
  obtain ⟨b,bB,rfl⟩ := mem_image.mp zB
  rw [cross_dist,cross_dist] at eq
  exact congrArg (site c 1) (good.right b bB a aA e eA eq)

end Erdos132.TemplatePlacement
#print axioms Erdos132.TemplatePlacement.card_place
#print axioms Erdos132.TemplatePlacement.cross_dist
#print axioms Erdos132.TemplatePlacement.own_dist
#print axioms Erdos132.TemplatePlacement.disjoint
#print axioms Erdos132.TemplatePlacement.separate
#print axioms Erdos132.TemplatePlacement.unique_right
#print axioms Erdos132.TemplatePlacement.unique_left
