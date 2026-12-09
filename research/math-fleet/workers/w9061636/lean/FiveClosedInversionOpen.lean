import FiveClosedInversion
import FiveCommonOpenAction

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

/-- The quintic equation expresses the inverse abscissa in the ordinate-inverted ring. -/
theorem inverse_abscissa_mem_closed {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (X Y : F) (nonzero : Y ≠ 0) (curve : Y ^ 2 = X ^ 5 - X) :
    X⁻¹ ∈ openChart f X Y := by
  have x_nonzero : X ≠ 0 := by
    intro zero
    have square : Y ^ 2 = 0 := by simpa [zero] using curve
    exact (pow_ne_zero 2 nonzero) square
  have equation : X * (X ^ 4 - 1) = Y ^ 2 := by
    rw [curve]
    ring
  have formula : X⁻¹ = (X ^ 4 - 1) * (Y⁻¹) ^ 2 := by
    apply mul_left_cancel₀ x_nonzero
    calc
      X * X⁻¹ = 1 := mul_inv_cancel₀ x_nonzero
      _ = Y ^ 2 * (Y⁻¹) ^ 2 := by
        rw [← mul_pow, mul_inv_cancel₀ nonzero, one_pow]
      _ = X * ((X ^ 4 - 1) * (Y⁻¹) ^ 2) := by
        rw [← equation]
        ring
  rw [formula]
  exact (openChart f X Y).mul_mem
    ((openChart f X Y).sub_mem
      ((openChart f X Y).pow_mem (abscissa_mem f X Y) 4)
      (openChart f X Y).one_mem)
    ((openChart f X Y).pow_mem (inverse_ordinate_mem f X Y) 2)

variable (k : Type*) [Field k]

abbrev closedOpen : Subring (ClosedFunctionField k) :=
  openChart (closedConstants k) (closedX k) (closedY k)

theorem inversion_preserves_closed_open :
    ∀ z ∈ closedOpen k, inversion k z ∈ closedOpen k := by
  have inverse_x : (closedX k)⁻¹ ∈ closedOpen k :=
    inverse_abscissa_mem_closed (closedConstants k) (closedX k) (closedY k)
      (closed_y_ne_zero k) (closed_equation k)
  have stable :
      closedOpen k ≤ (closedOpen k).comap (inversion k).toRingHom := by
    apply Subring.closure_le.mpr
    intro z member
    change inversion k z ∈ closedOpen k
    rcases member with constant | coordinate
    · obtain ⟨a, rfl⟩ := constant
      rw [(inversion_coordinates k).2.2]
      exact constant_mem (closedConstants k) (closedX k) (closedY k) a
    · have coordinate_cases : z = closedX k ∨ z = closedY k ∨ z = (closedY k)⁻¹ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using coordinate
      rcases coordinate_cases with rfl | rfl | rfl
      · rw [(inversion_coordinates k).1]
        simpa only [div_eq_mul_inv, neg_one_mul] using
          (closedOpen k).neg_mem inverse_x
      · rw [(inversion_coordinates k).2.1]
        simpa only [div_eq_mul_inv, inv_pow] using
          (closedOpen k).mul_mem
            (ordinate_mem (closedConstants k) (closedX k) (closedY k))
            ((closedOpen k).pow_mem inverse_x 3)
      · rw [map_inv₀, (inversion_coordinates k).2.1]
        simpa only [inv_div, div_eq_mul_inv] using
          (closedOpen k).mul_mem
            ((closedOpen k).pow_mem
              (abscissa_mem (closedConstants k) (closedX k) (closedY k)) 3)
            (inverse_ordinate_mem (closedConstants k) (closedX k) (closedY k))
  intro z member
  exact stable member

/-- The actual reciprocal field automorphism restricts to the common open. -/
def closedInversion : closedOpen k ≃+* closedOpen k :=
  restrictAction (closedOpen k) (inversion k) (inversion_preserves_closed_open k)
    4 (by decide) (by
      intro z
      change inversionHom k (inversionHom k (inversionHom k (inversionHom k z))) = z
      exact inversion_hom_four k z)

theorem closed_inversion_coe (z : closedOpen k) :
    ((closedInversion k z : closedOpen k) : ClosedFunctionField k) = inversion k z := rfl

theorem closed_inversion_order : closedInversion k ^ 4 = 1 := by
  apply RingEquiv.ext
  intro z
  apply Subtype.ext
  change inversionHom k (inversionHom k (inversionHom k (inversionHom k z))) = z
  exact inversion_hom_four k z

#print axioms inverse_abscissa_mem_closed
#print axioms inversion_preserves_closed_open
#print axioms closed_inversion_coe
#print axioms closed_inversion_order

end
end BealCM.FiveFibre.CommonOpen
