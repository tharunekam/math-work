module
public import DiameterChart
public section

namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/-- The diameter disk supplies an isometric supporting chart at each of its
points of tangency with a diameter endpoint. -/
theorem support_chart_of_diameter (A : Finset Plane) (x z : Plane) (D : ℝ)
    (pos : 0 < D) (partner : dist x z = D) (upper : ∀ y ∈ A, dist y z ≤ D) :
    ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1 := by
  let k := (z 0 - x 0) / D
  let l := (z 1 - x 1) / D
  have hvec : (z 0-x 0)^2 + (z 1-x 1)^2 = D^2 := by
    rw [←dist_sq_coords,dist_comm,partner]
  have norm : k^2+l^2=1 := by
    dsimp [k,l]
    field_simp
    nlinarith only [hvec]
  let f := fun p : Plane => WithLp.toLp 2 ![l * p 0 - k * p 1, k * p 0 + l * p 1]
  have f₀ (p : Plane) : f p 0 = l*p 0-k*p 1 := rfl
  have f₁ (p : Plane) : f p 1 = k*p 0+l*p 1 := rfl
  refine ⟨f,isometry_iff_dist_eq.mpr ?_,?_⟩
  · intro a b
    have e : dist (f a) (f b)^2 = dist a b ^ 2 := by
      rw [dist_sq_coords, dist_sq_coords, f₀, f₀, f₁, f₁]
      calc
        _ = (k^2+l^2) * ((a 0-b 0)^2 + (a 1-b 1)^2) := by ring
        _ = _ := by rw [norm,one_mul]
    nlinarith only [e, (dist_nonneg : 0 ≤ dist (f a) (f b)), (dist_nonneg : 0 ≤ dist a b)]
  · intro y hy
    rw [f₁,f₁]
    have bound : dist y z ^ 2 ≤ D^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (upper y hy)) (add_nonneg pos.le (dist_nonneg : 0 ≤ dist y z))]
    rw [dist_sq_coords] at bound
    have both : (z 0-x 0)*x 0+(z 1-x 1)*x 1 ≤ (z 0-x 0)*y 0+(z 1-x 1)*y 1 := by
      nlinarith only [hvec,bound,sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1)]
    dsimp [k,l]
    field_simp
    linarith only [both]

#print axioms support_chart_of_diameter
end Erdos132.DiameterArc
