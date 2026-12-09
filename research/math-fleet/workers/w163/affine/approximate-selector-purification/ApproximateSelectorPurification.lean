import Mathlib

namespace W163.ApproximateSelectorPurification

section Closure

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The normal-form closure step, represented explicitly by a sum of two vectors. -/
def Step (W : Submodule K V) (q : V →ₗ[K] V) (x : V) : Prop :=
  ∃ u ∈ W, ∃ v ∈ W, x = u + q v

theorem step_contains (W : Submodule K V) (q : V →ₗ[K] V)
    (x : V) (hx : x ∈ W) : Step W q x := by
  exact ⟨x, hx, 0, W.zero_mem, by simp⟩

theorem step_idempotent (W : Submodule K V) (q : V →ₗ[K] V)
    (hq : ∀ v : V, q (q v) = q v) (x : V)
    (hx : Step W q x) : Step W q (q x) := by
  rcases hx with ⟨u, hu, v, hv, rfl⟩
  refine ⟨0, W.zero_mem, u + v, W.add_mem hu hv, ?_⟩
  simp only [map_add, hq, zero_add]

/-- Previous invariance survives adding a new idempotent when its commutator
    image is already in the old subspace. The argument works over any field. -/
theorem step_preserves (W : Submodule K V) (q f : V →ₗ[K] V)
    (hf : ∀ v ∈ W, f v ∈ W)
    (hcomm : ∀ v : V, f (q v) - q (f v) ∈ W)
    (x : V) (hx : Step W q x) : Step W q (f x) := by
  rcases hx with ⟨u, hu, v, hv, rfl⟩
  refine ⟨f u + (f (q v) - q (f v)), W.add_mem (hf u hu) (hcomm v),
    f v, hf v hv, ?_⟩
  rw [map_add]
  abel

theorem idempotent_split (q : V →ₗ[K] V)
    (hq : ∀ v : V, q (q v) = q v) (x : V) :
    ∃ u v : V, q u = 0 ∧ q v = v ∧ x = u + v := by
  refine ⟨x - q x, q x, ?_, hq x, ?_⟩
  · rw [map_sub, hq, sub_self]
  · abel

/-- An error with self-adjoint action and image in the bad subspace
    vanishes on its orthogonal complement. -/
theorem error_vanishes (B : V → V → K) (W : Submodule K V)
    (T : V →ₗ[K] V)
    (hnd : ∀ v : V, (∀ w : V, B v w = 0) → v = 0)
    (hadj : ∀ v w : V, B (T v) w = B v (T w))
    (hrange : ∀ v : V, T v ∈ W)
    (x : V) (hx : ∀ w ∈ W, B x w = 0) : T x = 0 := by
  apply hnd
  intro w
  exact (hadj x w).trans (hx (T w) (hrange w))

end Closure

/-- Compression defect identity in any ring, written with subtraction.
    In characteristic two subtraction and addition agree. -/
theorem compressed_defect {R : Type*} [Ring R] (a p : R)
    (hp : p * p = p) :
    (p*a*p)*(p*a*p) - p*a*p =
      p*(a*a-a)*p - p*a*(1-p)*a*p := by
  calc
    _ = (p*a)*(p*p)*a*p - p*a*p := by noncomm_ring
    _ = p*a*p*a*p - p*a*p := by rw [hp]
    _ = _ := by noncomm_ring

theorem combined_budget (L s μ ν : ℚ) :
    2*L*(2*s*(s-1)*μ+(2*s-1)*ν) + 4*L*(s*μ+ν/2) =
      4*L*s*(s*μ+ν) := by ring

#print axioms step_contains
#print axioms step_idempotent
#print axioms step_preserves
#print axioms idempotent_split
#print axioms error_vanishes
#print axioms compressed_defect
#print axioms combined_budget

end W163.ApproximateSelectorPurification
