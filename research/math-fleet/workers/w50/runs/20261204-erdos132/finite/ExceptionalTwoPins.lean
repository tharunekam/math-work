import ExceptionalCatalogueTransfer
import Mathlib.Geometry.Euclidean.Sphere.Basic

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.PlanarGram (Plane sqDist)
open EuclideanGeometry

private theorem same_circle (center ref p : Plane)
    (same : sqDist center p=sqDist center ref) :
    p ∈ (⟨center,dist ref center⟩ : Sphere Plane) := by
  change dist p center=dist ref center
  have lengths : dist center p=dist center ref :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp same
  calc
    dist p center = dist center p := dist_comm _ _
    _ = dist center ref := lengths
    _ = dist ref center := dist_comm _ _

/-- Two distinct pins cannot each have the same distance to the same three other sites. -/
theorem two_pins_forbid {k : Nat} [NeZero k] (word : Nat)
    (same : ∀ a b : Fin 5, a<2 → 2≤b →
      leafColour (k:=k) word a b=leafColour (k:=k) word a 2) : Impossible 5 k word := by
  intro p v _ _ edge
  let C : Sphere Plane := ⟨p 0,dist (p 2) (p 0)⟩
  let D : Sphere Plane := ⟨p 1,dist (p 2) (p 1)⟩
  have distinct : C ≠ D := fun eq => (p.injective.ne (by decide : (0 : Fin 5)≠1))
    (congrArg Sphere.center eq)
  have fixed (a b : Fin 5) (ha : a<2) (hb : 2≤b) : sqDist (p a) (p b)=sqDist (p a) (p 2) :=
    (edge a b (lt_of_lt_of_le ha hb)).trans ((congrArg v (same a b ha hb)).trans (edge a 2 ha).symm)
  have onC (b : Fin 5) (hb : 2≤b) : p b∈C := same_circle _ _ _ (fixed 0 b (by decide) hb)
  have onD (b : Fin 5) (hb : 2≤b) : p b∈D := same_circle _ _ _ (fixed 1 b (by decide) hb)
  have dim : Module.finrank ℝ Plane=2 := by simp [Plane]
  have forced := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two dim distinct
    (p.injective.ne (by decide : (2 : Fin 5)≠3))
    (onC 2 (by decide)) (onC 3 (by decide)) (onC 4 (by decide))
    (onD 2 (by decide)) (onD 3 (by decide)) (onD 4 (by decide))
  rcases forced with left|right
  · exact (p.injective.ne (by decide : (4 : Fin 5)≠2)) left
  · exact (p.injective.ne (by decide : (4 : Fin 5)≠3)) right

theorem denied6000 : Impossible 5 5 594092616 := two_pins_forbid _ (by decide +kernel)
theorem denied6001 : Impossible 5 4 174662216 := two_pins_forbid _ (by decide +kernel)

end Erdos132.FieldTables.Exceptional.Leaves
#print axioms Erdos132.FieldTables.Exceptional.Leaves.two_pins_forbid
#print axioms Erdos132.FieldTables.Exceptional.Leaves.denied6000
#print axioms Erdos132.FieldTables.Exceptional.Leaves.denied6001
