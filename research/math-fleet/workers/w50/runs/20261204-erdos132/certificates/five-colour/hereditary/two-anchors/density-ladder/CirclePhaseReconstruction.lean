import AngularStabilizer
import AngularGridCoordinates

namespace Erdos132.CirclePhaseReconstruction
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoPhaseCircle (grid)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

/-- A translated complex coordinate gives a genuine planar site. -/
noncomputable def place (o : Plane) : ℂˣ ↪ Plane where
  toFun u:=chart (chart.symm o+(u:ℂ))
  inj' := by
    intro u v same
    apply Units.ext
    exact add_left_cancel (chart.injective same)

theorem place_coordinate (o : Plane) (u : ℂˣ) : relative o (place o u)=(u:ℂ) := by
  change chart.symm (chart (chart.symm o+(u:ℂ)))-chart.symm o=(u:ℂ)
  rw [chart.symm_apply_apply,add_sub_cancel_left]

theorem place_encode (o : Plane) (u : ℂˣ) : encode o (place o u)=u := by
  apply Units.ext
  have nz : relative o (place o u)≠0:=by rw [place_coordinate];exact u.ne_zero
  rw [TwoPhaseCircle.marked_coordinate nz,place_coordinate]

theorem units_place (o : Plane) (Y : Finset ℂˣ) : units (Y.map (place o)) o=Y := by
  classical
  ext u
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp h
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hy
    simpa only [place_encode] using hv
  · intro h
    exact mem_image.mpr ⟨place o u,mem_map.mpr ⟨u,h,rfl⟩,place_encode o u⟩

/-- The physical support of an arbitrary number of phases. Distinct powers
index pairwise disjoint regular polygons on precisely the original circle.
Completing them preserves all chord lengths. -/
theorem reconstruct (H : Subgroup ℂˣ) [Fintype H] {B : Finset Plane} {o : Plane} {r : ℝ}
    (hr : 0<r) (circle : ∀y∈B,dist o y=r)
    (stable : AngularStabilizer.fill H (units B o/units B o)=units B o/units B o) :
    let m:=Fintype.card H
    let hm : 0<m:=Fintype.card_pos
    let T:=(units B o).image (fun u=>u^m)
    ∃(C : Finset Plane) (u : ↥T → ℂˣ),
      B⊆C ∧ C.card=T.card*m ∧ spectrum B=spectrum C ∧
      (∀i, ‖(u i:ℂ)‖=r ∧ (u i)^m=i.val) ∧
      (∀i j, i≠j → Disjoint (grid m hm o (u i)) (grid m hm o (u j))) ∧
      C=univ.biUnion (fun i : ↥T=>grid m hm o (u i)) := by
  classical
  let X:=units B o
  let m:=Fintype.card H
  have hm : 0<m:=Fintype.card_pos
  letI : NeZero m:=⟨hm.ne'⟩
  let T:=X.image (fun u=>u^m)
  let Y:=AngularStabilizer.fill H X
  let C:=Y.map (place o)
  have chooseRep (i : ↥T) : ∃u∈X,u^m=i.val := mem_image.mp i.property
  choose u inX power using chooseRep
  have normX (v : ℂˣ) (hv : v∈X) : ‖(v:ℂ)‖=r := by
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    rw [value hr circle hy,relative_norm,circle y hy]
  have normY (v : ℂˣ) (hv : v∈Y) : ‖(v:ℂ)‖=r := by
    obtain ⟨a,ha,y,hy,rfl⟩:=mem_mul.mp hv
    have memH : a∈H := (AngularStabilizer.mem_carrier H).mp ha
    let z : rootsOfUnity m ℂ:=⟨a,(mem_rootsOfUnity _ _).mpr
      ((AngularCosetStructure.membership H a).mp memH)⟩
    have zone : ‖(a:ℂ)‖=1 := RegularRingCoordinates.root_norm z
    rw [Units.val_mul,norm_mul,zone,one_mul,normX y hy]
  have onC (y : Plane) (hy : y∈C) : dist o y=r := by
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hy
    rw [←relative_norm,place_coordinate,normY v hv]
  have sub : B⊆C := by
    intro y hy
    have nz:=TwoPhaseCircle.coordinate_ne hr circle hy
    have isY : encode o y∈Y := AngularStabilizer.sub_fill H X (mem_image_of_mem _ hy)
    apply mem_map.mpr
    refine ⟨encode o y,isY,relative_inj o ?_⟩
    rw [place_coordinate,TwoPhaseCircle.marked_coordinate nz]
  have size : C.card=T.card*m := by rw [C,card_map];exact AngularStabilizer.fill_card H X
  have same : spectrum B=spectrum C := by
    apply TwoPhaseCircle.spectrum_eq_of_quotients hr onC sub
    rw [show units C o=Y from units_place o Y]
    exact ((AngularStabilizer.fill_div H X).trans stable).le
  have separate (i j : ↥T) (different : i≠j) : Disjoint (grid m hm o (u i)) (grid m hm o (u j)) := by
    apply disjoint_left.mpr
    intro y hi hj
    have e:=((TwoPhaseCircle.grid_iff m hm o (u i) y).mp hi).2
    have f:=((TwoPhaseCircle.grid_iff m hm o (u j) y).mp hj).2
    exact different (Subtype.ext (((power i).symm.trans e.symm).trans (f.trans (power j))))
  refine ⟨C,u,sub,size,same,fun i=>⟨normX _ (inX i),power i⟩,separate,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hy
    have vt : v^m∈T := (AngularStabilizer.mem_fill H X v).mp hv
    let i : ↥T:=⟨v^m,vt⟩
    refine mem_biUnion.mpr ⟨i,mem_univ _,(TwoPhaseCircle.grid_iff m hm o (u i) _).mpr ⟨?_,?_⟩⟩
    · rw [place_coordinate];exact v.ne_zero
    · rw [place_encode];exact (power i).symm
  · intro hy
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hy
    obtain ⟨nz,e⟩:=(TwoPhaseCircle.grid_iff m hm o (u i) y).mp hi
    have yt : (encode o y)^m∈T := by rw [e,power];exact i.property
    refine mem_map.mpr ⟨encode o y,(AngularStabilizer.mem_fill H X _).mpr yt,relative_inj o ?_⟩
    rw [place_coordinate,TwoPhaseCircle.marked_coordinate nz]

end Erdos132.CirclePhaseReconstruction
#print axioms Erdos132.CirclePhaseReconstruction.reconstruct
