import LinearFieldCore

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace EuclideanMidpointRigidity.EikonalNormal

variable {d : ℕ}

private theorem radial_product (C : Cubic d)
    (normSquare : ∀ v : Space d, ‖K C v v‖ = ‖v‖ ^ 2) (x : Space d) :
    K C x (K C x x) = ‖x‖ ^ 2 • x := by
  apply ext_inner_right ℝ
  intro w
  let γ : ℝ → Space d := fun t ↦ x + t • w
  have atZero : γ 0 = x := by simp [γ]
  have dγ : HasDerivAt γ w 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have zeroProduct (u v : Space d) : K (0 : Cubic d) u v = 0 := rfl
  have dF : HasDerivAt (fun t : ℝ ↦ K C (γ t) (γ t))
      (K C x w + K C x w) 0 := by
    simpa only [atZero, zeroProduct, zero_add, K_symm C w x] using
      hasDerivAt_K (hasDerivAt_const (0 : ℝ) C) dγ dγ
  have equalFunctions :
      (fun t : ℝ ↦ ⟪K C (γ t) (γ t), K C (γ t) (γ t)⟫_ℝ) =
        (fun t : ℝ ↦ ⟪γ t, γ t⟫_ℝ * ⟪γ t, γ t⟫_ℝ) := by
    funext t
    simp only [real_inner_self_eq_norm_sq, normSquare, pow_two]
  have dNorm := dγ.inner ℝ dγ
  have derivativeRight := dNorm.mul dNorm
  have derivativeLeft := dF.inner ℝ dF
  rw [equalFunctions] at derivativeLeft
  have comparison := derivativeLeft.unique derivativeRight
  have transpose :
      ⟪K C x w, K C x x⟫_ℝ = ⟪K C x (K C x x), w⟫_ℝ :=
    (K_selfAdjoint C x w (K C x x)).trans (real_inner_comm _ _)
  have reverseTranspose :
      ⟪K C x x, K C x w⟫_ℝ = ⟪K C x (K C x x), w⟫_ℝ :=
    (show ⟪K C x x, K C x w⟫_ℝ = ⟪K C x w, K C x x⟫_ℝ from
      real_inner_comm _ _).trans transpose
  have swap : ⟪w, x⟫_ℝ = ⟪x, w⟫_ℝ := real_inner_comm _ _
  simp only [atZero, inner_add_left, inner_add_right, transpose,
    reverseTranspose, real_inner_self_eq_norm_sq] at comparison
  rw [swap] at comparison
  rw [real_inner_smul_left]
  nlinarith only [comparison]

private theorem unit_preimage (C : Cubic d)
    (normSquare : ∀ v : Space d, ‖K C v v‖ = ‖v‖ ^ 2)
    (y : Space d) (hy : ‖y‖ = 1) (different : K C y y ≠ -y) :
    ∃ x : Space d, ‖x‖ = 1 ∧ K C x x = y := by
  let w := y + K C y y
  have nonzero : w ≠ 0 := by
    intro h
    apply different
    change y + K C y y = 0 at h
    calc
      K C y y = -y + (y + K C y y) := by abel
      _ = -y := by rw [h, add_zero]
  have positive : 0 < ‖w‖ := norm_pos_iff.mpr nonzero
  let x := ‖w‖⁻¹ • w
  have hx : ‖x‖ = 1 := by
    simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), positive.ne']
  have fixed : K C y w = w := by
    have radial := radial_product C normSquare y
    change K C y (y + K C y y) = y + K C y y
    rw [K_add_right, radial, hy, one_pow, one_smul, add_comm]
  have fixedUnit : K C y x = x := by
    change C.val y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • w
    rw [map_smul]
    exact congrArg (fun z : Space d ↦ ‖w‖⁻¹ • z) fixed
  have pairing : ⟪K C x x, y⟫_ℝ = 1 := by
    rw [K_selfAdjoint, K_symm C x y, fixedUnit, real_inner_self_eq_norm_sq, hx]
    norm_num
  have hF : ‖K C x x‖ = 1 := by rw [normSquare, hx, one_pow]
  refine ⟨x, hx, sub_eq_zero.mp ?_⟩
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have reversePairing : ⟪y, K C x x⟫_ℝ = 1 :=
    (show ⟪y, K C x x⟫_ℝ = ⟪K C x x, y⟫_ℝ from real_inner_comm _ _).trans pairing
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
    pairing, reversePairing, hF, hy, one_pow] <;> ring

/-- On a normalized eikonal cubic, the scalar normal quartic forces skew-adjointness. -/
theorem skew_of_eikonal_scalar (C : Cubic d) (M : Space d →L[ℝ] Space d)
    (normSquare : ∀ v : Space d, ‖K C v v‖ = ‖v‖ ^ 2)
    (scalar : ∀ x : Space d,
      5 * ⟪M (K C x x), K C x x⟫_ℝ =
        4 * ⟪K C x (M x), K C x x⟫_ℝ) :
    ∀ u v : Space d, ⟪M u, v⟫_ℝ = -⟪u, M v⟫_ℝ := by
  let q : Space d → ℝ := fun x ↦ ⟪M x, x⟫_ℝ
  have transfer (x : Space d) (hx : ‖x‖ = 1) :
      5 * q (K C x x) = 4 * q x := by
    have radial : K C x (K C x x) = x := by
      simpa only [hx, one_pow, one_smul] using radial_product C normSquare x
    simpa only [q, K_selfAdjoint C x (M x) (K C x x), radial] using scalar x
  have sphereZero (z : Space d) (hz : ‖z‖ = 1) : q z = 0 := by
    have member (v : Space d) : v ∈ sphere (0 : Space d) 1 ↔ ‖v‖ = 1 := by
      simp only [mem_sphere, dist_zero_right]
    have continuousAbs : Continuous (fun v : Space d ↦ |q v|) :=
      (M.continuous.inner continuous_id).abs
    obtain ⟨y, hy, _, maximum⟩ :=
      (isCompact_sphere (0 : Space d) 1).exists_sSup_image_eq_and_ge
        ⟨z, (member z).mpr hz⟩ continuousAbs.continuousOn
    have yUnit := (member y).mp hy
    have zeroY : q y = 0 := by
      by_cases anti : K C y y = -y
      · have equation := transfer y yUnit
        simp only [anti, q, map_neg, inner_neg_left, inner_neg_right, neg_neg] at equation
        dsimp only [q]
        linarith only [equation]
      · obtain ⟨x, xUnit, preimage⟩ := unit_preimage C normSquare y yUnit anti
        have ratio := congrArg abs (transfer x xUnit)
        rw [preimage, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ratio
        have bound := maximum x ((member x).mpr xUnit)
        change |q x| ≤ |q y| at bound
        apply abs_eq_zero.mp
        linarith only [ratio, bound, abs_nonneg (q y)]
    have bound := maximum z ((member z).mpr hz)
    change |q z| ≤ |q y| at bound
    rw [zeroY, abs_zero] at bound
    exact abs_eq_zero.mp (le_antisymm bound (abs_nonneg _))
  have diagonal (x : Space d) : q x = 0 := by
    by_cases zero : x = 0
    · simp [q, zero]
    have positive : 0 < ‖x‖ := norm_pos_iff.mpr zero
    have unit : ‖‖x‖⁻¹ • x‖ = 1 := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), positive.ne']
    have equation := sphereZero (‖x‖⁻¹ • x) unit
    simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right] at equation
    exact (mul_eq_zero.mp ((mul_eq_zero.mp equation).resolve_left (inv_ne_zero positive.ne'))).resolve_left
      (inv_ne_zero positive.ne')
  intro u v
  have equation := diagonal (u + v)
  have zu := diagonal u
  have zv := diagonal v
  dsimp only [q] at equation zu zv
  have swap : ⟪M v, u⟫_ℝ = ⟪u, M v⟫_ℝ := real_inner_comm _ _
  simp only [map_add, inner_add_left, inner_add_right] at equation
  rw [swap] at equation
  linarith only [equation, zu, zv]

end EuclideanMidpointRigidity.EikonalNormal
end
