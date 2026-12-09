import FiveCommonOpenAction

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable {R K F : Type*} [CommRing R] [Field K] [Field F]

theorem coefficient_extension (j : R →+* K) (c : K →+* F) (X Y : F) :
    openChart (c.comp j) X Y ≤ openChart c X Y := by
  apply Subring.closure_le.mpr
  intro z member
  rcases member with coefficient | coordinate
  · obtain ⟨r, rfl⟩ := coefficient
    exact constant_mem c X Y (j r)
  · exact Subring.subset_closure (Or.inr coordinate)

/-- Inclusion of the integral common open into its actual generic common open. -/
def coefficientInclusion (j : R →+* K) (c : K →+* F) (X Y : F) :
    openChart (c.comp j) X Y →+* openChart c X Y :=
  Subring.inclusion (coefficient_extension j c X Y)

theorem coefficient_inclusion_injective (j : R →+* K) (c : K →+* F) (X Y : F) :
    Function.Injective (coefficientInclusion j c X Y) :=
  Subring.inclusion_injective (coefficient_extension j c X Y)

/-- An actual integral common-open action extends to the generated
generic common-open ring whenever its field action preserves the
coefficient field. Both restrictions agree through the actual inclusion. -/
theorem coefficient_extension_action (j : R →+* K) (c : K →+* F) (X Y : F)
    (σ : K ≃+* K) (Φ : F ≃+* F)
    (coefficients : ∀ a, Φ (c a) = c (σ a))
    (χ : openChart (c.comp j) X Y ≃+* openChart (c.comp j) X Y)
    (restriction : ∀ s, ((χ s : openChart (c.comp j) X Y) : F) = Φ s)
    (n : ℕ) (positive : 0 < n) (order : Φ ^ n = 1) :
    ∃ action : openChart c X Y ≃+* openChart c X Y,
      (∀ s, ((action s : openChart c X Y) : F) = Φ s) ∧
      action.toRingHom.comp (coefficientInclusion j c X Y) =
        (coefficientInclusion j c X Y).comp χ.toRingHom ∧
      action ^ n = 1 := by
  let integral := openChart (c.comp j) X Y
  let generic := openChart c X Y
  have contained : integral ≤ generic := coefficient_extension j c X Y
  have on_integral (z : integral) : Φ (z : F) ∈ generic := by
    rw [← restriction z]
    exact contained (χ z).property
  have stable : ∀ z ∈ generic, Φ z ∈ generic := by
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
  have iteration (m : ℕ) (z : F) : (Φ^[m]) z = (Φ ^ m) z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      rfl
  have period (z : F) : (Φ^[n]) z = z := by
    rw [iteration, order]
    rfl
  let action := restrictAction generic Φ stable n positive period
  have on_generic (z : generic) : ((action z : generic) : F) = Φ z := rfl
  have powers (m : ℕ) (z : generic) :
      (((action ^ m) z : generic) : F) = (Φ ^ m) (z : F) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [pow_succ']
      change ((action ((action ^ m) z) : generic) : F) = Φ ((Φ ^ m) (z : F))
      rw [on_generic, ih]
  refine ⟨action, on_generic, ?_, ?_⟩
  · apply RingHom.ext
    intro z
    apply Subtype.ext
    exact (on_generic (coefficientInclusion j c X Y z)).trans (restriction z).symm
  · apply RingEquiv.ext
    intro z
    apply Subtype.ext
    rw [powers, order]
    rfl

#print axioms coefficient_extension
#print axioms coefficient_inclusion_injective
#print axioms coefficient_extension_action

end
end BealCM.FiveFibre.CommonOpen
