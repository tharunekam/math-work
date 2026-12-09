import FiveGenericCommonOpenAction

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable {R K F : Type*} [CommRing R] [Field K] [Field F]

/-- A compatible integral chart action and coefficient-field action
preserve the actual generated geometric common open. -/
theorem coefficient_extension_stable (j : R →+* K) (c : K →+* F) (X Y : F)
    (σ : K ≃+* K) (Φ : F ≃+* F)
    (coefficients : ∀ a, Φ (c a) = c (σ a))
    (χ : openChart (c.comp j) X Y ≃+* openChart (c.comp j) X Y)
    (restriction : ∀ s, ((χ s : openChart (c.comp j) X Y) : F) = Φ s) :
    ∀ z ∈ openChart c X Y, Φ z ∈ openChart c X Y := by
  let integral := openChart (c.comp j) X Y
  let generic := openChart c X Y
  have contained : integral ≤ generic := coefficient_extension j c X Y
  have on_integral (z : integral) : Φ (z : F) ∈ generic := by
    rw [← restriction z]
    exact contained (χ z).property
  change generic ≤ generic.comap Φ.toRingHom
  apply Subring.closure_le.mpr
  intro z member
  change Φ z ∈ generic
  rcases member with coefficient | coordinate
  · obtain ⟨r, rfl⟩ := coefficient
    rw [coefficients]
    exact constant_mem c X Y (σ r)
  · have alternatives : z = X ∨ z = Y ∨ z = Y⁻¹ := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using coordinate
    rcases alternatives with rfl | rfl | rfl
    · exact on_integral ⟨X, abscissa_mem (c.comp j) X Y⟩
    · exact on_integral ⟨Y, ordinate_mem (c.comp j) X Y⟩
    · exact on_integral ⟨Y⁻¹, inverse_ordinate_mem (c.comp j) X Y⟩

/-- The actual geometric common-open action follows from the actual
integral ring automorphism and its coefficient-field extension. Its
inverse is supplied by those same two inverse automorphisms. -/
theorem coefficient_extension_equiv (j : R →+* K) (c : K →+* F) (X Y : F)
    (σ : K ≃+* K) (Φ : F ≃+* F)
    (coefficients : ∀ a, Φ (c a) = c (σ a))
    (χ : openChart (c.comp j) X Y ≃+* openChart (c.comp j) X Y)
    (restriction : ∀ s, ((χ s : openChart (c.comp j) X Y) : F) = Φ s) :
    ∃ action : openChart c X Y ≃+* openChart c X Y,
      (∀ s, ((action s : openChart c X Y) : F) = Φ s) ∧
      action.toRingHom.comp (coefficientInclusion j c X Y) =
        (coefficientInclusion j c X Y).comp χ.toRingHom := by
  let integral := openChart (c.comp j) X Y
  let generic := openChart c X Y
  have inverse_coefficients (a : K) : Φ.symm (c a) = c (σ.symm a) := by
    apply Φ.injective
    rw [Φ.apply_symm_apply, coefficients, σ.apply_symm_apply]
  have inverse_restriction (s : integral) :
      ((χ.symm s : integral) : F) = Φ.symm s := by
    apply Φ.injective
    calc
      Φ ((χ.symm s : integral) : F) = ((χ (χ.symm s) : integral) : F) :=
        (restriction (χ.symm s)).symm
      _ = (s : F) := congrArg (fun z : integral => (z : F)) (χ.apply_symm_apply s)
      _ = Φ (Φ.symm (s : F)) := (Φ.apply_symm_apply (s : F)).symm
  have forward := coefficient_extension_stable j c X Y σ Φ coefficients χ restriction
  have backward := coefficient_extension_stable j c X Y σ.symm Φ.symm
    inverse_coefficients χ.symm inverse_restriction
  let action : generic ≃+* generic := {
    toFun := fun z => ⟨Φ z, forward z z.property⟩
    invFun := fun z => ⟨Φ.symm z, backward z z.property⟩
    left_inv := fun z => Subtype.ext (Φ.symm_apply_apply z)
    right_inv := fun z => Subtype.ext (Φ.apply_symm_apply z)
    map_mul' := fun z w => Subtype.ext (map_mul Φ z w)
    map_add' := fun z w => Subtype.ext (map_add Φ z w) }
  refine ⟨action, (fun _ => rfl), ?_⟩
  apply RingHom.ext
  intro z
  apply Subtype.ext
  exact (restriction z).symm

#print axioms coefficient_extension_stable
#print axioms coefficient_extension_equiv

end
end BealCM.FiveFibre.CommonOpen
