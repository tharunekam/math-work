import FiveCommonOpenBaseChange
import FiveCommonOpenFibreMaps

namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

/-- The existing actual integral-open transport respects a specified
identification of the embedded coefficient map. -/
theorem common_open_action_basechange_identified
    {R F G : Type*} [CommRing R] [Field F] [Field G]
    (ψ : F →+* G) (f : R →+* F) (f' : R →+* G)
    (coefficients : ψ.comp f = f') (X Y : F)
    (Φ : F ≃+* F) (Ψ : G ≃+* G)
    (compatible : ∀ z, ψ (Φ z) = Ψ (ψ z))
    (χ : openChart f X Y ≃+* openChart f X Y)
    (restriction : ∀ z, ((χ z : openChart f X Y) : F) = Φ z) :
    ∃ equivalence : openChart f X Y ≃+* openChart f' (ψ X) (ψ Y),
      ∃ action : openChart f' (ψ X) (ψ Y) ≃+* openChart f' (ψ X) (ψ Y),
        (∀ z, ((equivalence z : openChart f' (ψ X) (ψ Y)) : G) = ψ z) ∧
        (∀ z, ((action z : openChart f' (ψ X) (ψ Y)) : G) = Ψ z) ∧
        action.toRingHom.comp equivalence.toRingHom =
          equivalence.toRingHom.comp χ.toRingHom := by
  subst f'
  exact common_open_action_basechange ψ f X Y Φ Ψ compatible χ restriction

/-- An actual integral-open automorphism and its lifted coefficient
automorphism construct the geometric common-open action. The original
integral open is retained, together with its genuine generic inclusion. -/
theorem geometric_common_open_extension
    {R K F G : Type*} [CommRing R] [Field K] [Field F] [Field G]
    (ψ : F →+* G) (f : R →+* F) (j : R →+* K) (c : K →+* G)
    (coefficient_square : ψ.comp f = c.comp j) (X Y : F)
    (Φ : F ≃+* F) (Ψ : G ≃+* G)
    (compatible : ∀ z, ψ (Φ z) = Ψ (ψ z))
    (χ : openChart f X Y ≃+* openChart f X Y)
    (restriction : ∀ z, ((χ z : openChart f X Y) : F) = Φ z)
    (σ : K ≃+* K) (coefficients : ∀ a, Ψ (c a) = c (σ a)) :
    ∃ generic : openChart f X Y →+* openChart c (ψ X) (ψ Y),
      ∃ action : openChart c (ψ X) (ψ Y) ≃+* openChart c (ψ X) (ψ Y),
        Function.Injective generic ∧
        (∀ z, ((generic z : openChart c (ψ X) (ψ Y)) : G) = ψ z) ∧
        (∀ z, ((action z : openChart c (ψ X) (ψ Y)) : G) = Ψ z) ∧
        generic.comp χ.toRingHom = action.toRingHom.comp generic := by
  obtain ⟨equivalence, transported, image, transported_restriction, _⟩ :=
    common_open_action_basechange_identified ψ f (c.comp j) coefficient_square
      X Y Φ Ψ compatible χ restriction
  obtain ⟨action, action_restriction, _⟩ :=
    coefficient_extension_equiv j c (ψ X) (ψ Y) σ Ψ coefficients
      transported transported_restriction
  let generic := (coefficientInclusion j c (ψ X) (ψ Y)).comp equivalence.toRingHom
  have generic_image (z : openChart f X Y) :
      ((generic z : openChart c (ψ X) (ψ Y)) : G) = ψ z := image z
  have injective : Function.Injective generic := by
    intro z w equal
    apply Subtype.ext
    apply ψ.injective
    simpa only [generic_image] using
      congrArg (fun s : openChart c (ψ X) (ψ Y) => (s : G)) equal
  refine ⟨generic, action, injective, generic_image, action_restriction, ?_⟩
  apply RingHom.ext
  intro z
  apply Subtype.ext
  change ((generic (χ z) : openChart c (ψ X) (ψ Y)) : G) =
    ((action (generic z) : openChart c (ψ X) (ψ Y)) : G)
  rw [generic_image, restriction, compatible, action_restriction, generic_image]

/-- The actual function-field embedding gives the complete affine
base-change square for the geometric generic inclusion. -/
theorem curve_open_map_geometric_extension
    {R K F G : Type*} [CommRing R] [Field K] [Field F] [Field G]
    (ψ : F →+* G) (f : R →+* F) (j : R →+* K) (c : K →+* G)
    (coefficient_square : ψ.comp f = c.comp j)
    (P : Polynomial R) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X)
    (generic_equation :
      (ψ Y) ^ 2 = ((P.map j).map c).eval (ψ X))
    (generic : openChart f X Y →+* openChart c (ψ X) (ψ Y))
    (image : ∀ z, ((generic z : openChart c (ψ X) (ψ Y)) : G) = ψ z) :
    generic.comp (curveOpenMap f P X Y equation) =
      (curveOpenMap c (P.map j) (ψ X) (ψ Y) generic_equation).comp
        (doubleCoverMap j P (P.map j) rfl) := by
  have source := curve_open_map_coordinates f P X Y equation
  have target := curve_open_map_coordinates c (P.map j) (ψ X) (ψ Y) generic_equation
  have mapped_constant (r : R) :
      doubleCoverMap j P (P.map j) rfl (scalar P r) = scalar (P.map j) (j r) := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, scalar]
  have mapped_x :
      doubleCoverMap j P (P.map j) rfl (xcoord P) = xcoord (P.map j) := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, xcoord]
  have mapped_y :
      doubleCoverMap j P (P.map j) rfl (ycoord P) = ycoord (P.map j) := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, ycoord]
  apply double_cover_hom_ext P
  · intro r
    simp only [RingHom.comp_apply, source.1, mapped_constant, target.1]
    apply Subtype.ext
    rw [image]
    exact RingHom.congr_fun coefficient_square r
  · simp only [RingHom.comp_apply, source.2.1, mapped_x, target.2.1]
    apply Subtype.ext
    exact image (abscissa f X Y)
  · simp only [RingHom.comp_apply, source.2.2, mapped_y, target.2.2]
    apply Subtype.ext
    exact image ⟨Y, ordinate_mem f X Y⟩

#print axioms common_open_action_basechange_identified
#print axioms geometric_common_open_extension
#print axioms curve_open_map_geometric_extension

end
end BealCM.FiveFibre.CommonOpen
