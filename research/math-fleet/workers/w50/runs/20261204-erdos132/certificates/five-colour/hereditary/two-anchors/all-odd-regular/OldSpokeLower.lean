import AngularChordMultiplicity

namespace Erdos132.OldSpokeLower
open Finset AngularChordMultiplicity CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

noncomputable def hits (P B : Finset Plane) (x : Plane) : Finset Plane :=
  P.filter (fun y => dist x y∈spectrum B)

private theorem fiber {B : Finset Plane} {o x : Plane} {r : ℝ}
    (circle : ∀y∈B,dist o y=r) (nc : x≠o) (d : ℝ) :
    (B.filter (fun y => dist x y=d)).card≤2 := by
  classical
  let C : EuclideanGeometry.Sphere Plane := ⟨o,r⟩
  let F : EuclideanGeometry.Sphere Plane := ⟨x,d⟩
  have two := CircleIncidence.overlap_le_two B (show C≠F from
    fun h => nc (congrArg EuclideanGeometry.Sphere.center h).symm)
  apply le_trans _ two
  apply card_le_card
  intro y hy
  obtain ⟨old,atX⟩ := mem_filter.mp hy
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨old,EuclideanGeometry.mem_sphere'.mpr (circle y old)⟩,
    mem_filter.mpr ⟨old,EuclideanGeometry.mem_sphere'.mpr atX⟩⟩

/-- The original circle sites with new spoke lengths are charged at most
twice to each ambient distance absent from the circle's chord set. -/
theorem charging {A B P : Finset Plane} {x o : Plane} {r : ℝ}
    (sub : B⊆A) (cover : B⊆P) (circle : ∀y∈B,dist o y=r)
    (hx : x∈A) (outside : x∉B) (nc : x≠o) :
    B.card≤(hits P B x).card+2*((spectrum A) \ (spectrum B)).card := by
  classical
  let F := B.filter (fun y => dist x y∉spectrum B)
  let L := spectrum A \ spectrum B
  have toLabel (y : Plane) (hy : y∈F) : dist x y∈L := by
    obtain ⟨old,missing⟩ := mem_filter.mp hy
    have xy : x≠y := fun h => outside (h.symm ▸ old)
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,sub old,xy⟩,rfl⟩,missing⟩
  have count := card_eq_sum_card_fiberwise toLabel
  have cap (d : ℝ) : (F.filter (fun y => dist x y=d)).card≤2 := by
    apply le_trans _ (fiber circle nc d)
    apply card_le_card
    intro y hy
    obtain ⟨inF,atD⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp inF).1,atD⟩
  have upper : F.card≤L.card*2 := by
    rw [count]
    calc
      _ ≤ ∑_d∈L,(2:ℕ) := sum_le_sum (fun d _ => cap d)
      _ = _ := by simp
  have split := B.card_filter_add_card_filter_not (fun y => dist x y∈spectrum B)
  have old : B.filter (fun y => dist x y∈spectrum B) ⊆ hits P B x := by
    intro y hy
    obtain ⟨inB,tag⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨cover inB,tag⟩
  have lower := card_le_card old
  change (B.filter (fun y => dist x y∈spectrum B)).card+F.card=B.card at split
  change B.card≤(hits P B x).card+2*L.card
  omega

/-- Every noncentral exterior observer hits old chords at at least floor(t/2)
different vertices of its actual reconstructed regular t-gon. -/
theorem at_least_half_order {A B P : Finset Plane} {o x : Plane} {r : ℝ} {t : ℕ}
    (sub : B⊆A) (cover : B⊆P) (size : 5≤A.card) (dense : 2*A.card<3*B.card)
    (period : B.card≤t) (top : t≤A.card)
    (quotient_order : t=(units B o/units B o).card)
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (hx : x∈A) (outside : x∉B) (nc : x≠o)
    (rare : (rareDistances A).card≤1) : t/2≤(hits P B x).card := by
  have mass := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at mass
  have angular := quotient_card positive circle
  rw [←quotient_order] at angular
  have inD : spectrum B⊆spectrum A := by
    intro d hd
    obtain ⟨⟨v,w⟩,off,l⟩ := mem_image.mp hd
    obtain ⟨hv,hw,ne⟩ := mem_offDiag.mp off
    exact mem_image.mpr ⟨(v,w),mem_offDiag.mpr ⟨sub hv,sub hw,ne⟩,l⟩
  have covered := charging sub cover circle hx outside nc
  rw [card_sdiff_of_subset inD] at covered
  have monotone := card_le_card inD
  omega

/-- Existential interface from original finite Euclidean sites to a single
geometric order, scale and polygon with the lower bound for every observer. -/
theorem recover_with_spokes {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (size : 5≤A.card) (dense : 2*A.card<3*B.card)
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (rare : (rareDistances A).card≤1) :
    ∃t : ℕ, ∃ht : 0<t, B.card≤t ∧ t≤A.card ∧ ∃a : ℂ, ∃ha : a≠0,
      ‖a‖=r ∧ B⊆polygonOf t ht (chart.symm o) a ha ∧
      spectrum B=spectrum (polygonOf t ht (chart.symm o) a ha) ∧
      ∀x∈A,x∉B → x≠o → t/2≤(hits (polygonOf t ht (chart.symm o) a ha) B x).card := by
  have order := quotient_le_ambient sub size dense positive circle rare
  have exactCard := units_card positive circle
  have small : 2*(units B o/units B o).card<3*(units B o).card := by omega
  obtain ⟨ht,a,ha,norm,cover,all⟩ := cover_with_full_spectrum positive circle
    (card_pos.mp (by omega)) small
  have lower := card_le_card cover
  rw [polygonOf_card] at lower
  refine ⟨_,ht,lower,order,a,ha,norm,cover,all,?_⟩
  intro x hx out nc
  exact at_least_half_order sub cover size dense lower order rfl positive circle hx out nc rare

end Erdos132.OldSpokeLower
#print axioms Erdos132.OldSpokeLower.charging
#print axioms Erdos132.OldSpokeLower.at_least_half_order
#print axioms Erdos132.OldSpokeLower.recover_with_spokes
