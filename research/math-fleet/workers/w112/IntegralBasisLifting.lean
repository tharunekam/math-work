import Mathlib

/-!
# Lifting integral coordinates from a kernel and chosen quotient generators

The input map `s` sends each quotient vector to its chosen lift. The output
adds that lift to the kernel vector expressed in the prescribed coordinates.
Applied with finitely supported integer functions, bijectivity gives existence
and uniqueness of the integral coefficients of the combined columns.
-/

namespace W112

/-- Every integral vector has unique coefficients in a kernel basis together
with chosen lifts of the standard quotient generators. -/
theorem splitIntegralBasisCoefficients {ι κ M : Type*}
    [AddCommGroup M] [Module ℤ M]
    (q : M →ₗ[ℤ] (κ →₀ ℤ)) (s : (κ →₀ ℤ) →ₗ[ℤ] M)
    (hs : ∀ y, q (s y) = y) (b : Module.Basis ι ℤ (LinearMap.ker q)) :
    Function.Bijective (fun v : (ι →₀ ℤ) × (κ →₀ ℤ) =>
      (b.repr.symm v.1 : M) + s v.2) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    change (b.repr.symm x : M) + s y = (b.repr.symm x' : M) + s y' at h
    have hx : q (b.repr.symm x : M) = 0 := (b.repr.symm x).property
    have hx' : q (b.repr.symm x' : M) = 0 := (b.repr.symm x').property
    have he := congrArg q h
    rw [map_add, map_add, hx, hx', hs y, hs y', zero_add, zero_add] at he
    subst y'
    have hk : b.repr.symm x = b.repr.symm x' := Subtype.ext (add_right_cancel h)
    exact Prod.ext (b.repr.symm.injective hk) rfl
  · intro z
    have hz : q (z - s (q z)) = 0 := by rw [map_sub, hs, sub_self]
    let k : LinearMap.ker q := ⟨z - s (q z), hz⟩
    refine ⟨(b.repr k, q z), ?_⟩
    change (b.repr.symm (b.repr k) : M) + s (q z) = z
    rw [b.repr.symm_apply_apply]
    exact sub_add_cancel z (s (q z))

end W112
