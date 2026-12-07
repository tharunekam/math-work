import SevenOfEleven
import SevenOnGrid
import NormalizedObserver
import PublishedCircleCenter

namespace Erdos132.ElevenCircleConclusion
open Finset
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open TwoRingGeometry (spectrum)
open scoped Classical

/-- Seven concyclic sites suffice on eleven ambient sites. The strictly new
boundary is exactly seven, since eight exceeds two thirds of eleven. -/
theorem two_rare {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    (eleven : A.card=11) (seven : 7≤B.card) (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) : 2≤(rareDistances A).card := by
  classical
  by_contra! rare
  have low : (rareDistances A).card≤1 := by omega
  obtain ⟨t,ht,bt,tn,u,ur,cover,_⟩:=SevenOfEleven.polygon sub eleven seven hr circle low
  have budget:=FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at budget
  have labels (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      dist x y∈spectrum A := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  have all (p : Plane) (hp : p∈A) : p=o ∨ dist p o=r := by
    by_contra! fail
    have notCenter : p≠chart (chart.symm o) := by simpa only [chart.apply_symm_apply] using fail.1
    have notCircle : dist p (chart (chart.symm o))≠‖(u:ℂ)‖ := by
      simpa only [chart.apply_symm_apply,ur] using fail.2
    obtain ⟨z,hz,S,x,len,count,nc,off,lc,edges,spokes⟩:=
      NormalizedObserver.extract sub ht (chart.symm o) (u:ℂ) u.ne_zero cover
        (spectrum A) labels hp notCenter notCircle
    exact SevenOnGrid.no_seven (by omega) tn hz S (by omega) x nc off len (by omega) edges spokes
  exact rare.not_ge (PublishedCircleCenter.two_rare A o r (by omega) all)

end Erdos132.ElevenCircleConclusion
#print axioms Erdos132.ElevenCircleConclusion.two_rare
