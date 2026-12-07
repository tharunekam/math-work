import RelativeCoordinateRank
import CircleFieldTower

namespace Erdos132.RelativeSquaredDistanceField
open Finset CircleFieldStep CircleFieldTower
open scoped ComplexConjugate Classical

theorem square (z w : ℂ) : value z w = (z-w)*(conj z-conj w) := by
  rw [value,dist_eq_norm,Complex.sq_norm,←Complex.mul_conj,map_sub]

/-- A normalized coordinate and its conjugate solve the very same
monic quadratic over the two actual squared distances to 0 and 1. -/
theorem roots (z : ℂ) :
    z^2-(1+value z 0-value z 1)*z+value z 0=0 ∧
    (conj z)^2-(1+value z 0-value z 1)*conj z+value z 0=0 := by
  simp only [square,map_zero,map_one,sub_zero]
  constructor <;> ring

theorem both_quadratic (K : IntermediateField ℚ ℂ) (z : ℂ)
    (a : value z 0 ∈ K) (b : value z 1 ∈ K) :
    (∃ u v : K, z^2+(u:ℂ)*z+(v:ℂ)=0) ∧
    (∃ u v : K, (conj z)^2+(u:ℂ)*(conj z)+(v:ℂ)=0) := by
  let c : K := ⟨-(1+value z 0-value z 1),K.neg_mem (K.sub_mem (K.add_mem K.one_mem a) b)⟩
  let d : K := ⟨value z 0,a⟩
  obtain ⟨h,h'⟩ := roots z
  constructor
  · refine ⟨c,d,?_⟩
    change z^2+(-(1+value z 0-value z 1))*z+value z 0=0
    linear_combination h
  · refine ⟨c,d,?_⟩
    change (conj z)^2+(-(1+value z 0-value z 1))*conj z+value z 0=0
    linear_combination h'

theorem realized_or_zero (A : Finset ℂ) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) :
    value x y ∈ spectrum A ∨ value x y=0 := by
  classical
  by_cases eq : x=y
  · right
    simp [eq,value]
  · left
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,eq⟩,rfl⟩

/-- The entire normalized site set is quadratic over any field
containing its actual positive squared-distance palette. -/
theorem all_coordinates (A : Finset ℂ) (K : IntermediateField ℚ ℂ) (zero : 0 ∈ A)
    (one : 1 ∈ A) (includes : ∀ d ∈ spectrum A, d ∈ K) (z : ℂ) (hz : z ∈ A) :
    (∃ u v : K, z^2+(u:ℂ)*z+(v:ℂ)=0) ∧
    (∃ u v : K, (conj z)^2+(u:ℂ)*(conj z)+(v:ℂ)=0) := by
  apply both_quadratic
  · rcases realized_or_zero A hz zero with h|e
    · exact includes _ h
    · rw [e]; exact K.zero_mem
  · rcases realized_or_zero A hz one with h|e
    · exact includes _ h
    · rw [e]; exact K.zero_mem

/-- Conversely the entire squared-distance palette lies in every field
containing the normalized coordinates and their conjugates. -/
theorem all_lengths (A : Finset ℂ) (K : IntermediateField ℚ ℂ)
    (sites : ∀ z ∈ A, z ∈ K ∧ conj z ∈ K) : ∀ d ∈ spectrum A, d ∈ K := by
  intro d hd
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
  rw [square]
  exact K.mul_mem (K.sub_mem (sites _ hx).1 (sites _ hy).1)
    (K.sub_mem (sites _ hx).2 (sites _ hy).2)

end Erdos132.RelativeSquaredDistanceField
#print axioms Erdos132.RelativeSquaredDistanceField.square
#print axioms Erdos132.RelativeSquaredDistanceField.roots
#print axioms Erdos132.RelativeSquaredDistanceField.both_quadratic
#print axioms Erdos132.RelativeSquaredDistanceField.all_coordinates
#print axioms Erdos132.RelativeSquaredDistanceField.all_lengths
