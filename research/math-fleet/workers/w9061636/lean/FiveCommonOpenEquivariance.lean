import FiveCommonOpenAction

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable {R F K : Type*} [CommRing R] [Field F] [CommRing K]

/-- A ring map out of the common open is determined by coefficients
and the two curve coordinates. The inverse ordinate is determined by
its genuine unit relation. -/
theorem open_hom_ext (f : R →+* F) (X Y : F) (nonzero : Y ≠ 0)
    (q₁ q₂ : openChart f X Y →+* K)
    (coefficients : ∀ r, q₁ (coefficientMap f X Y r) = q₂ (coefficientMap f X Y r))
    (abscissa_eq : q₁ (abscissa f X Y) = q₂ (abscissa f X Y))
    (ordinate_eq : q₁ ⟨Y, ordinate_mem f X Y⟩ = q₂ ⟨Y, ordinate_mem f X Y⟩) :
    q₁ = q₂ := by
  let S := openChart f X Y
  have inverse : q₁ ⟨Y⁻¹, inverse_ordinate_mem f X Y⟩ =
      q₂ ⟨Y⁻¹, inverse_ordinate_mem f X Y⟩ := by
    let u := ordinateUnit f X Y nonzero
    have units : Units.map q₁ u = Units.map q₂ u := Units.ext ordinate_eq
    exact congrArg (fun v : Kˣ => (v⁻¹ : Kˣ).val) units
  have whole (z : F) (member : z ∈ S) :
      q₁ ⟨z, member⟩ = q₂ ⟨z, member⟩ := by
    induction member using Subring.closure_induction with
    | mem z hz =>
      rcases hz with constant | coordinate
      · obtain ⟨r, rfl⟩ := constant
        exact coefficients r
      · have coordinate_cases : z = X ∨ z = Y ∨ z = Y⁻¹ := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using coordinate
        rcases coordinate_cases with rfl | rfl | rfl
        · exact abscissa_eq
        · exact ordinate_eq
        · exact inverse
    | zero =>
      change q₁ 0 = q₂ 0
      rw [map_zero, map_zero]
    | one =>
      change q₁ 1 = q₂ 1
      rw [map_one, map_one]
    | add x y hx hy equalX equalY =>
      change q₁ (⟨x, hx⟩ + ⟨y, hy⟩) = q₂ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, equalX, equalY]
    | neg x hx equalX =>
      change q₁ (-⟨x, hx⟩) = q₂ (-⟨x, hx⟩)
      rw [map_neg, map_neg, equalX]
    | mul x y hx hy equalX equalY =>
      change q₁ (⟨x, hx⟩ * ⟨y, hy⟩) = q₂ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, map_mul, equalX, equalY]
  exact RingHom.ext (fun z => whole z.val z.property)

/-- The field formulas become exact equations in the actual open ring
after multiplication by its invertible denominator. -/
theorem clear_rational_open_action (f : R →+* F) (X Y : F)
    (χ : openChart f X Y ≃+* openChart f X Y) (ρ : F ≃+* F)
    (restriction : ∀ s, ((χ s : openChart f X Y) : F) = ρ s)
    (D : (openChart f X Y)ˣ) (A C : R)
    (xaction : ρ X = f A * X / ((D : openChart f X Y) : F))
    (yaction : ρ Y = f C * Y / ((D : openChart f X Y) : F) ^ 3) :
    (D : openChart f X Y) * χ (abscissa f X Y) =
      coefficientMap f X Y A * abscissa f X Y ∧
    (D : openChart f X Y) ^ 3 * χ ⟨Y, ordinate_mem f X Y⟩ =
      coefficientMap f X Y C * ⟨Y, ordinate_mem f X Y⟩ := by
  have denominator : ((D : openChart f X Y) : F) ≠ 0 :=
    (D.isUnit.map (openChart f X Y).subtype).ne_zero
  constructor
  · apply Subtype.ext
    change ((D : openChart f X Y) : F) *
      ((χ (abscissa f X Y) : openChart f X Y) : F) = f A * X
    rw [restriction]
    change ((D : openChart f X Y) : F) * ρ X = f A * X
    rw [xaction]
    field_simp [denominator] <;> ring
  · apply Subtype.ext
    change ((D : openChart f X Y) : F) ^ 3 *
      ((χ ⟨Y, ordinate_mem f X Y⟩ : openChart f X Y) : F) = f C * Y
    rw [restriction]
    rw [yaction]
    field_simp [denominator] <;> ring

/-- Cleared coordinate equations prove equality of the complete
reduction square on the actual generated common-open rings. -/
theorem rational_open_reduction_equivariance (f : R →+* F) (X Y : F)
    (nonzero : Y ≠ 0) (q : openChart f X Y →+* K)
    (χ : openChart f X Y ≃+* openChart f X Y) (ψ : K ≃+* K)
    (D : (openChart f X Y)ˣ) (A C : R)
    (coefficients : ∀ r, q (χ (coefficientMap f X Y r)) =
      ψ (q (coefficientMap f X Y r)))
    (generic_x : (D : openChart f X Y) * χ (abscissa f X Y) =
      coefficientMap f X Y A * abscissa f X Y)
    (generic_y : (D : openChart f X Y) ^ 3 * χ ⟨Y, ordinate_mem f X Y⟩ =
      coefficientMap f X Y C * ⟨Y, ordinate_mem f X Y⟩)
    (closed_x : q (D : openChart f X Y) * ψ (q (abscissa f X Y)) =
      q (coefficientMap f X Y A) * q (abscissa f X Y))
    (closed_y : q (D : openChart f X Y) ^ 3 * ψ (q ⟨Y, ordinate_mem f X Y⟩) =
      q (coefficientMap f X Y C) * q ⟨Y, ordinate_mem f X Y⟩) :
    q.comp χ.toRingHom = ψ.toRingHom.comp q := by
  apply open_hom_ext f X Y nonzero _ _ coefficients
  · change q (χ (abscissa f X Y)) = ψ (q (abscissa f X Y))
    apply (D.isUnit.map q).mul_left_cancel
    calc
      _ = q ((D : openChart f X Y) * χ (abscissa f X Y)) := (map_mul q _ _).symm
      _ = _ := congrArg q generic_x
      _ = _ := by rw [map_mul, ← closed_x]
  · change q (χ ⟨Y, ordinate_mem f X Y⟩) = ψ (q ⟨Y, ordinate_mem f X Y⟩)
    apply ((D.isUnit.map q).pow 3).mul_left_cancel
    calc
      _ = q ((D : openChart f X Y) ^ 3 * χ ⟨Y, ordinate_mem f X Y⟩) := by
        rw [map_mul, map_pow]
      _ = _ := congrArg q generic_y
      _ = _ := by rw [map_mul, ← closed_y]

#print axioms open_hom_ext
#print axioms clear_rational_open_action
#print axioms rational_open_reduction_equivariance
end
end BealCM.FiveFibre.CommonOpen
