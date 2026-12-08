import ScaleneRegularHoles

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.RegularRingCoordinates (chart polygon polygon_card polygon_circle)
open OMA.S_erdos_132 (rareDistances)

/-- The fifteen-site boundary of the non-antipodal chord estimate. The
three complementary roots must form a scalene triangle, whereas every
outside observer produces a reflection preserving that same triangle. -/
theorem six_diameter_circle (S : Finset Plane) (size : S.card=15) (D : ℝ)
    (a : (Fin 6 × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀p∈ends a,dist p O=R) : 2≤(rareDistances S).card := by
  classical
  by_cases anti : D=2*R
  · apply three_unmatched_concentric S 6 (by decide) size D a inside pairs upper O
    intro p hp
    rw [circle p hp,anti]
    ring
  by_contra! failed
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨_,core,_,free,frequencies,b,hb,scale,grid,full⟩ :=
    six_diameter_circle_equality S size D a inside pairs upper scarce O R
      (fun z hz=>(dist_comm O z).trans (circle z hz)) anti
  let T := ends a
  let c := chart.symm O
  let P := polygon 15 c b hb
  have sub : T⊆S := ends_subset inside
  have placed : T⊆P := grid
  have cardT : T.card=12 := ends_card a
  have cardP : P.card=15 := polygon_card _ _ _ _
  obtain ⟨allHues,count⟩ := three_unmatched_core_spectrum S 6 (by decide) size D a inside pairs upper scarce
  have pal : (spectrum S).card=7 := allHues ▸ count
  have same : spectrum P=spectrum S := full.symm.trans allHues
  have radial (z : Plane) (hz : z∈P) : dist O z=R := by
    have circleP := polygon_circle 15 c b hb z hz
    simpa only [c,chart.apply_symm_apply,scale,dist_comm z O] using circleP
  let i : Fin 6 := 0
  have sep : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have used : D∈spectrum S := mem_image.mpr ⟨(a (i,false),a (i,true)),
    mem_offDiag.mpr ⟨inside _,inside _,sep⟩,pairs i⟩
  obtain ⟨rows,holes⟩ := fifteen_circle_sparse_holes S T P sub placed size cardT cardP pal same O R D
    (scale ▸ norm_pos_iff.mpr hb) radial used core free frequencies
  have cardE : (S\T).card=3 := by rw [card_sdiff_of_subset sub,size,cardT]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(S\T).card)
  obtain ⟨xo,fibers⟩ := rows x hx
  apply scalene_holes_exclude_observer c b hb T placed cardT x (by simpa [c] using xo) _ holes
  intro p hp
  let d := dist x p
  have different : x≠p := fun eq=>(mem_sdiff.mp hx).2 (eq.symm ▸ hp)
  have hd : d∈(spectrum S).erase D := mem_erase.mpr ⟨free x hx p (sub hp),mem_image.mpr
    ⟨(x,p),mem_offDiag.mpr ⟨(mem_sdiff.mp hx).1,sub hp,different⟩,rfl⟩⟩
  let F := T.filter (fun q=>dist x q=d)
  have nF : F.card=2 := fibers d hd
  have pF : p∈F := mem_filter.mpr ⟨hp,rfl⟩
  have nonempty : 0<(F.erase p).card := by rw [card_erase_of_mem pF,nF];decide
  obtain ⟨q,hq⟩ := card_pos.mp nonempty
  obtain ⟨diff,qF⟩ := mem_erase.mp hq
  obtain ⟨qT,eq⟩ := mem_filter.mp qF
  exact ⟨q,qT,diff.symm,eq.symm⟩

/-- Three unmatched sites yield two globally rare lengths whenever at least
six disjoint physical diameters have all their endpoints on one circle. -/
theorem three_unmatched_concyclic_six_up (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀p∈ends a,dist p O=R) : 2≤(rareDistances S).card := by
  by_cases big : 7≤m
  · exact three_unmatched_concyclic S m big size D a inside pairs upper O R circle
  have six : m=6 := by omega
  subst m
  exact six_diameter_circle S size D a inside pairs upper O R circle

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.six_diameter_circle
#print axioms Erdos132.NearPerfectMatching.three_unmatched_concyclic_six_up
