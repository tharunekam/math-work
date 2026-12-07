import CollinearAxialModel
import SingletonActualAnchors
import PlanarGram
import TwelveBisectorProfiles

namespace Erdos132.TwelveSingleton.NormalizedAnchors
open Finset
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def xy (p : Plane) : XY := (p 0,p 1)
private theorem xy_injective : Function.Injective xy := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private noncomputable def coord (a b : Plane) (s : ℝ) (p : Plane) : XY :=
  let w := Erdos132.SingletonDistanceField.anchor (xy a) (xy b) (xy p)
  (s*w.1,s*w.2)

private theorem coord_injective {a b : Plane} (ab : a≠b) {s : ℝ} (nonzero : s≠0) :
    Function.Injective (coord a b s) := by
  intro p z same
  apply xy_injective
  apply Erdos132.SingletonDistanceField.anchor_injective (xy_injective.ne ab)
  exact Prod.ext (mul_left_cancel₀ nonzero (congrArg Prod.fst same))
    (mul_left_cancel₀ nonzero (congrArg Prod.snd same))

private theorem coord_zero (a b : Plane) (s : ℝ) : coord a b s a=axis 0 := by
  simp [coord,axis,Erdos132.SingletonDistanceField.anchor,Erdos132.SingletonDistanceField.relative,
    Erdos132.SingletonDistanceField.det,Erdos132.CircleCubes.dot]

private theorem coord_end {a b : Plane} (ab : a≠b) (s : ℝ) : coord a b s b=axis s := by
  have nz := Erdos132.CircleCubes.dSq_ne_zero (xy_injective.ne ab)
  have norm : Erdos132.CircleCubes.dot (Erdos132.SingletonDistanceField.relative (xy a) (xy b))
      (Erdos132.SingletonDistanceField.relative (xy a) (xy b)) = Erdos132.CircleCubes.dSq (xy a) (xy b) := by
    unfold Erdos132.CircleCubes.dot Erdos132.SingletonDistanceField.relative Erdos132.CircleCubes.dSq
    ring
  simp [coord,axis,Erdos132.SingletonDistanceField.anchor,norm,Erdos132.SingletonDistanceField.det,nz]

private theorem measure {a b : Plane} (ab : a≠b) (s : ℝ) (p z : Plane) :
    sq (coord a b s p) (coord a b s z)=
      (s^2/Erdos132.CircleCubes.dSq (xy a) (xy b))*(dist p z)^2 := by
  let base := Erdos132.SingletonDistanceField.anchor (xy a) (xy b)
  let d := Erdos132.CircleCubes.dSq (xy a) (xy b)
  have nz : d≠0 := Erdos132.CircleCubes.dSq_ne_zero (xy_injective.ne ab)
  have eq := Erdos132.SingletonDistanceField.anchor_isometry (xy_injective.ne ab) (xy p) (xy z)
  have plain : Erdos132.CircleCubes.dSq (xy p) (xy z)=dist p z^2 :=
    (Erdos132.PlanarGram.sqDist_coords p z).symm
  calc
    sq (coord a b s p) (coord a b s z) =
      s^2*((((base (xy p)).1-(base (xy z)).1)^2)+((base (xy p)).2-(base (xy z)).2)^2) := by
        unfold sq coord base
        ring
    _ = (s^2/d)*Erdos132.CircleCubes.dSq (xy p) (xy z) := by
      rw [←eq]
      change _=(s^2/d)*(d*((((base (xy p)).1-(base (xy z)).1)^2)+((base (xy p)).2-(base (xy z)).2)^2))
      field_simp [nz] <;> ring
    _ = _ := by rw [plain]

private theorem axial {S : Set Plane} (line : Collinear ℝ S) {a b c : Plane}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (ne : a≠b) (s : ℝ) : (coord a b s c).2=0 := by
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (line.mem_affineSpan_of_mem_of_ne ha hb hc ne)
  have at_i (i : Fin 2) : c i=r*(b i-a i)+a i := by
    rw [←hr,AffineMap.lineMap_apply]
    rfl
  dsimp [coord,Erdos132.SingletonDistanceField.anchor,Erdos132.SingletonDistanceField.det,
    Erdos132.SingletonDistanceField.relative,xy]
  rw [at_i 0,at_i 1]
  ring

/-- Physical distances use common positive hue values in both charts. -/
structure PhysicalAnchor (A : Finset Plane) (last : Fin 5) where
  pins : Fin 4 ↪ Plane
  lengths : Fin 5 ↪ ℝ
  positive : ∀i, 0<lengths i
  supported : ∀i, pins i∈A
  palette : ∀p∈A, ∀z∈A, p≠z → ∃i : Fin 5, dist p z=lengths i
  d01 : dist (pins 0) (pins 1)=lengths 0
  d02 : dist (pins 0) (pins 2)=lengths 1
  d03 : dist (pins 0) (pins 3)=lengths 2
  d12 : dist (pins 1) (pins 2)=lengths 3
  d13 : dist (pins 1) (pins 3)=lengths 2
  d23 : dist (pins 2) (pins 3)=lengths last

/-- Normalize any collinear realization of an admissible four-anchor shape.
The existing distance-field anchor is an explicit Euclidean similarity. -/
theorem PhysicalAnchor.model {A : Finset Plane} {last : Fin 5} (W : PhysicalAnchor A last)
    (col : Collinear ℝ (Set.range W.pins)) (s : ℝ) (positive : 0<s) :
    ∃t : ℝ, ∃ M : AxialModel s t last, M.sites.card=A.card := by
  classical
  let a := W.pins 0
  let b := W.pins 3
  have ne : a≠b := W.pins.injective.ne (by decide : (0:Fin 4)≠3)
  let f := coord a b s
  let k := s^2/Erdos132.CircleCubes.dSq (xy a) (xy b)
  have norm : Erdos132.CircleCubes.dSq (xy a) (xy b)=dist a b^2 :=
    (Erdos132.PlanarGram.sqDist_coords a b).symm
  have pos : 0<k := by
    dsimp [k]
    rw [norm]
    exact div_pos (sq_pos_of_pos positive) (sq_pos_of_pos (dist_pos.mpr ne))
  let hue : Fin 5 ↪ ℝ := ⟨fun i => k*(W.lengths i)^2,fun i j eq =>
    W.lengths.injective ((sq_eq_sq₀ (W.positive i).le (W.positive j).le).mp (mul_left_cancel₀ pos.ne' eq))⟩
  have inj : Function.Injective f := coord_injective ne positive.ne'
  have s0 : f (W.pins 0)=axis 0 := coord_zero _ _ _
  have ss : f (W.pins 3)=axis s := coord_end ne _
  have pin_y (i : Fin 4) : (f (W.pins i)).2=0 :=
    axial col ⟨0,rfl⟩ ⟨3,rfl⟩ ⟨i,rfl⟩ ne s
  have edge {i j : Fin 4} {h : Fin 5} (old : dist (W.pins i) (W.pins j)=W.lengths h) :
      sq (f (W.pins i)) (f (W.pins j))=hue h := by
    rw [measure ne s,old] <;> rfl
  have same := (edge W.d13).trans (edge W.d03).symm
  rw [ss,s0] at same
  have side : (f (W.pins 1)).1 * ((f (W.pins 1)).1-2*s)=0 := by
    simp only [axis,sq,pin_y 1] at same
    nlinarith only [same]
  have far : f (W.pins 1)=axis (2*s) := by
    rcases mul_eq_zero.mp side with zero|twice
    · have bad : f (W.pins 1)=f (W.pins 0) := by rw [s0]; exact Prod.ext zero (pin_y 1)
      exact ((by decide : (1:Fin 4)≠0) (W.pins.injective (inj bad))).elim
    · exact Prod.ext (sub_eq_zero.mp twice) (pin_y 1)
  let t := (f (W.pins 2)).1
  have moving : f (W.pins 2)=axis t := Prod.ext rfl (pin_y 2)
  let B := A.image f
  have present (i : Fin 4) : f (W.pins i)∈B := mem_image.mpr ⟨_,W.supported i,rfl⟩
  have Bpalette (p : XY) (hp : p∈B) (z : XY) (hz : z∈B) (different : p≠z) :
      ∃i : Fin 5, sq p z=hue i := by
    obtain ⟨p0,pa,rfl⟩ := mem_image.mp hp
    obtain ⟨z0,za,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hit⟩ := W.palette p0 pa z0 za (fun h => different (congrArg f h))
    exact ⟨i,(measure ne s p0 z0).trans (by rw [hit] <;> rfl)⟩
  have e01 := edge W.d01
  have e02 := edge W.d02
  have e03 := edge W.d03
  have e12 := edge W.d12
  have e23 := edge W.d23
  rw [s0,far] at e01
  rw [s0,moving] at e02
  rw [s0,ss] at e03
  rw [far,moving] at e12
  rw [moving,ss] at e23
  refine ⟨t,⟨B,hue,fun i => mul_pos pos (sq_pos_of_pos (W.positive i)),
    s0 ▸ present 0,far ▸ present 1,moving ▸ present 2,ss ▸ present 3,Bpalette,?_,?_,?_,?_,?_⟩,
    card_image_of_injective A inj⟩ <;> simp [axis,sq] at e01 e02 e03 e12 e23 <;> linarith

theorem PhysicalAnchor.five_noncollinear {A : Finset Plane} (W : PhysicalAnchor A 4)
    (large : 7≤A.card) : ¬Collinear ℝ (Set.range W.pins) := by
  intro line
  obtain ⟨t,M,size⟩ := W.model line 1 one_pos
  have small := M.five_size
  omega

theorem PhysicalAnchor.four_noncollinear {A : Finset Plane} (W : PhysicalAnchor A 3)
    (large : 7≤A.card) : ¬Collinear ℝ (Set.range W.pins) := by
  intro line
  obtain ⟨t,M,size⟩ := W.model line 2 (by norm_num)
  have small := M.four_size
  omega

/-- Every allowed four-anchor distance signature resolves its physical site in a
five-distance configuration of seven or more sites. -/
theorem PhysicalAnchor.resolving {A : Finset Plane} {last : Fin 5} (W : PhysicalAnchor A last)
    (shape : last=3 ∨ last=4) (large : 7≤A.card) :
    Function.Injective (fun p : Plane => fun i : Fin 4 => dist p (W.pins i)) := by
  classical
  intro p z h
  by_contra ne
  let P := (univ : Finset (Fin 4)).map W.pins
  have same (v : Plane) (hv : v∈P) : dist p v=dist z v := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact congrFun h i
  have col := Erdos132.TwelveSingleton.collinear_of_equal_profiles ne same
  have range : (P : Set Plane)=Set.range W.pins := by ext v; simp [P]
  rw [range] at col
  rcases shape with rfl|rfl
  · exact W.four_noncollinear large col
  · exact W.five_noncollinear large col

theorem PhysicalAnchor.hue_signatures_injective {A : Finset Plane} {last : Fin 5}
    (W : PhysicalAnchor A last) (shape : last=3 ∨ last=4) (large : 7≤A.card)
    {α κ : Type*} (sites : α ↪ Plane) (marks : α → Fin 4 → κ) (value : κ → ℝ)
    (agrees : ∀p i, dist (sites p) (W.pins i)=value (marks p i)) :
    Function.Injective marks := by
  intro p z h
  apply sites.injective
  apply W.resolving shape large
  funext i
  exact (agrees p i).trans ((congrArg value (congrFun h i)).trans (agrees z i).symm)

end Erdos132.TwelveSingleton.NormalizedAnchors
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.PhysicalAnchor.model
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.PhysicalAnchor.five_noncollinear
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.PhysicalAnchor.four_noncollinear
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.PhysicalAnchor.resolving
#print axioms Erdos132.TwelveSingleton.NormalizedAnchors.PhysicalAnchor.hue_signatures_injective
