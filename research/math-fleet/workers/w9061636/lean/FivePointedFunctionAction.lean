import FiveOddCoordinateTransport

namespace BealCM.FiveFibre.InertiaSupport

/-- A coefficient action fixing the original U,W functions induces the
pointed coordinate action by the three explicit scale identities. -/
theorem pointed_function_action {F : Type*} [Field F] (ρ : F ≃+* F)
    (U W r a μ l m d : F) (abscissa_scale : a ≠ 0) (ordinate_scale : μ ≠ 0)
    (fixU : ρ U = U) (fixW : ρ W = W)
    (scale_action : ρ a * l = a) (centre_action : a * d = ρ r - r)
    (ordinate_action : ρ μ * m = μ) :
    ρ ((U - r) / a) = l * ((U - r) / a - d) ∧
    ρ (W / μ) = m * (W / μ) := by
  have ha : ρ a ≠ 0 := by simpa using ρ.injective.ne abscissa_scale
  have hμ : ρ μ ≠ 0 := by simpa using ρ.injective.ne ordinate_scale
  constructor
  · rw [map_div₀, map_sub, fixU]
    apply (div_eq_iff ha).mpr
    calc
      U - ρ r = (U - r) - a * d := by linear_combination -centre_action
      _ = a * ((U - r) / a - d) := by
        field_simp [abscissa_scale]
        ring
      _ = (ρ a * l) * ((U - r) / a - d) :=
        congrArg (fun t => t * ((U - r) / a - d)) scale_action.symm
      _ = (l * ((U - r) / a - d)) * ρ a := by ring
  · rw [map_div₀, fixW]
    apply (div_eq_iff hμ).mpr
    calc
      W = μ * (W / μ) := by field_simp [ordinate_scale]
      _ = (ρ μ * m) * (W / μ) :=
        congrArg (fun t => t * (W / μ)) ordinate_action.symm
      _ = (m * (W / μ)) * ρ μ := by ring

#print axioms pointed_function_action
end BealCM.FiveFibre.InertiaSupport
