import LightDiskExcess
import RobustPencilEdges
import Mathlib

namespace Erdos132.RobustPencilIncidence
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec)
open Erdos132.DiskSampling (radius neighbours)

private def coord (x : Plane) : Vec := (x 0,x 1)

private theorem coord_inj : Function.Injective coord := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem coord_radius (x y : Plane) : radius (coord x) (coord y)=dist x y := by
  have h := Erdos132.DiskSampling.radius_sq (coord x) (coord y)
  have d : dist x y ^ 2=(x 0-y 0)^2+(x 1-y 1)^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]
  have e : radius (coord x) (coord y)^2=dist x y^2 := by
    rw [h,d]
    dsimp [coord,DiskBoundaryOrder.sq,DiskBoundaryOrder.dot]
    ring
  exact (sq_eq_sq₀ (Erdos132.DiskSampling.radius_nonneg _ _) dist_nonneg).mp e

private theorem card_neighbours (W : Finset Plane) (x : Plane) (P : Finset ℝ) :
    (neighbours (W.image coord) P (coord x)).card=(W.filter (fun w=>dist x w∈P)).card := by
  classical
  let N := neighbours (W.image coord) P (coord x)
  have eq : N.image Subtype.val=(W.filter (fun w=>dist x w∈P)).image coord := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨w,hw,eq⟩ := mem_image.mp i.property
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,?_⟩,eq⟩
      have m := (mem_filter.mp hi).2
      rwa [←eq,coord_radius] at m
    · intro hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      let i : ↥(W.image coord) := ⟨coord w,mem_image_of_mem _ (mem_filter.mp hw).1⟩
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      change radius (coord x) (coord w)∈P
      rw [coord_radius]
      exact (mem_filter.mp hw).2
  have count := congrArg Finset.card eq
  rw [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ coord_inj] at count
  exact count

/-- Physical form of the light-site bound, in exactly the Euclidean plane and
the ordinary unsquared distance used by the original problem. -/
theorem light_actual (A W : Finset Plane) (P T : Finset ℝ) (J : ℕ) (jpos : 0<J)
    (cap : ∀x∈A,(W.filter (fun w=>dist x w∈T)).card≤J)
    (below : ∀x∈A,∀w∈W,dist x w∉T→∀r∈P,dist x w<r) :
    (∑x∈A,((W.filter (fun w=>dist x w∈P)).card-1))≤8*P.card^2*J*W.card := by
  classical
  let U := W.image coord
  let X := A.image coord
  have h := Erdos132.DiskSampling.light_excess X U P J jpos (neighbours U T)
    (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [card_neighbours]
      exact cap x hx)
    (by
      intro z hz i missing r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨w,hw,eq⟩ := mem_image.mp i.property
      rw [←eq,coord_radius]
      refine below x hx w hw ?_ r hr
      intro m
      apply missing
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rwa [←eq,coord_radius])
  have c : U.card=W.card := card_image_of_injective _ coord_inj
  rw [c,Finset.sum_image (fun _ _ _ _ e=>coord_inj e)] at h
  simpa only [card_neighbours] using h

end Erdos132.RobustPencilIncidence
#print axioms Erdos132.RobustPencilIncidence.light_actual
