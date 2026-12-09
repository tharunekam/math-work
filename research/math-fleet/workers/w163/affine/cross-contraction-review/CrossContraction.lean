import Mathlib

namespace W163.CrossContraction

variable {K V X : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

/-- Schur corrections are affine in directions with isotropic image.
    The bilinear form here is the inverse nondegenerate leading block. -/
theorem schurShift
    (B : V →ₗ[K] V →ₗ[K] K) (J : Submodule K V)
    (hJ : ∀ u ∈ J, ∀ v ∈ J, B u v = 0)
    (e g : X →ₗ[K] V) (hg : ∀ x, g x ∈ J) (x y : X) :
    B ((e + g) x) ((e + g) y) =
      B (e x) (e y) + B (e x) (g y) + B (g x) (e y) := by
  simp only [LinearMap.add_apply, map_add]
  rw [hJ (g x) (hg x) (g y) (hg y)]
  abel

/-- Parallelogram test for the residual affine code on a whole scalar fiber. -/
theorem schurParallelogram
    (B : V →ₗ[K] V →ₗ[K] K) (J : Submodule K V)
    (hJ : ∀ u ∈ J, ∀ v ∈ J, B u v = 0)
    (e g h : X →ₗ[K] V) (hg : ∀ x, g x ∈ J) (hh : ∀ x, h x ∈ J)
    (x y : X) :
    B ((e + g + h) x) ((e + g + h) y) + B (e x) (e y) =
      B ((e + g) x) ((e + g) y) + B ((e + h) x) ((e + h) y) := by
  simp only [LinearMap.add_apply, map_add]
  rw [hJ (g x) (hg x) (h y) (hh y), hJ (h x) (hh x) (g y) (hg y)]
  abel

#print axioms schurShift
#print axioms schurParallelogram

end W163.CrossContraction
