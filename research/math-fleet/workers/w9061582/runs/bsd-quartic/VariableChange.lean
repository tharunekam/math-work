import Mathlib

/-! Coordinate-change group law from the canonical reduction
WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1 (blob 69da7aac64a2d54bdd52ce7c18a5ce9531b95890).
That Apache-2.0 reduction adapts PR #143719, commit
46f352b3075138397c179bcf00fe340d8fe0f565. -/

namespace BSDQuarticTransport

open WeierstrassCurve WeierstrassCurve.Affine

section VariableChangeEquiv

variable {F : Type*} [Field F]

lemma vc_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have hrel :
      (((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
          W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆)) =
      (C.u : F) ^ 6 *
        (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  change _ = 0 ↔ _ = 0
  rw [hrel, mul_eq_zero, or_iff_right hu6]

lemma vc_nonsingular_iff (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Nonsingular x y := by
  have : (C • W).IsElliptic := inferInstance
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
  exact vc_equation_iff W C x y

lemma vc_negY (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
    (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  change -((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
      W.a₁ * ((C.u : F) ^ 2 * x + C.r) - W.a₃ =
    (C.u : F) ^ 3 * (-y - (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x -
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) +
      (C.u : F) ^ 2 * C.s * x + C.t
  field_simp
  ring

lemma vc_slope [DecidableEq F] (W : WeierstrassCurve F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
      ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) =
    (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vc_negY]
      intro heq
      apply hy
      have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden_rel :
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) -
          W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
        (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      rw [vc_negY]; ring
    have hnum_rel :
        (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * ((C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) := by
      simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [hden_rel]
    change (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) / _ = _
    rw [hnum_rel]
    field_simp
  · have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hx'
    field_simp
    ring

lemma vc_addX (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
  change ((C.u : F) * ℓ + C.s) ^ 2 + W.a₁ * ((C.u : F) * ℓ + C.s) - W.a₂ -
      ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) =
    (C.u : F) ^ 2 * (ℓ ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ℓ -
      (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - x₁ - x₂) + C.r
  field_simp
  ring

lemma vc_addY (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ +
      (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
  rw [vc_addX]
  have hneg :
      ((C.u : F) * ℓ + C.s) * (((C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r) -
        ((C.u : F) ^ 2 * x₁ + C.r)) +
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
      (C.u : F) ^ 3 * (ℓ * ((C • W).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) +
        (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by ring
  rw [hneg, vc_negY]

lemma exists_variableChangeAddEquiv [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ x y (h : (C • W).toAffine.Nonsingular x y),
        ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x + C.r)
          ((C.u : F)^3*y + (C.u : F)^2*C.s*x + C.t),
          e (Point.some x y h) = Point.some _ _ h' := by
  let e : (C • W).toAffine.Point ≃+ W.toAffine.Point := {
    toFun P := match P with
      | 0 => 0
      | Point.some x y h =>
        Point.some ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((vc_nonsingular_iff W C x y).mpr h)
    invFun Q := match Q with
      | 0 => 0
      | Point.some x y h =>
        Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
          ((vc_nonsingular_iff W C _ _).mp (by
            have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have hx : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r = x := by
              field_simp; ring
            have hy : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
                (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.t = y := by
              field_simp; ring
            rw [hx, hy]
            exact h))
    left_inv P := by
      cases P with
      | zero => rfl
      | some x y h =>
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        simp only [Point.some.injEq]
        constructor <;> (field_simp; ring)
    right_inv Q := by
      cases Q with
      | zero => rfl
      | some x y h =>
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        simp only [Point.some.injEq]
        constructor <;> (field_simp; ring)
    map_add' P Q := by
      cases P with
      | zero =>
        change _ = 0 + _
        rw [zero_add]; rfl
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero =>
          change _ = _ + 0
          rw [add_zero]; rfl
        | some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
          · rw [Point.add_of_Y_eq hxy.1 hxy.2]
            have hx' : (C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r := by rw [hxy.1]
            have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                  ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) := by
              rw [vc_negY, hxy.1, hxy.2]
            exact (Point.add_of_Y_eq hx' hy').symm
          · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
                (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                  W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                    ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
              rintro ⟨hx', hy'⟩
              apply hxy
              have hx : x₁ = x₂ := by
                have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination hx'
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
              refine ⟨hx, ?_⟩
              rw [vc_negY, hx] at hy'
              have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₂ y₂) = 0 := by
                linear_combination hy'
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
            rw [Point.add_some hxy]
            dsimp only
            rw [Point.add_some hxy']
            simp only [Point.some.injEq]
            rw [vc_slope W C h₁.1 h₂.1 hxy]
            exact ⟨(vc_addX W C x₁ x₂ _).symm, (vc_addY W C x₁ x₂ y₁ _).symm⟩
  }
  exact ⟨e, fun _ _ h => ⟨(vc_nonsingular_iff W C _ _).mpr h, rfl⟩⟩

end VariableChangeEquiv

lemma transportInfinite {W : WeierstrassCurve ℚ} [W.IsElliptic] (C : VariableChange ℚ)
    (h : ∃ P : W.toAffine.Point, ¬ IsOfFinAddOrder P) :
    ∃ Q : (C • W).toAffine.Point, ¬ IsOfFinAddOrder Q := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨e, _⟩ := exists_variableChangeAddEquiv W C
  refine ⟨e.symm P, fun hQ => hP ?_⟩
  obtain ⟨k, hk, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, ?_⟩
  simpa only [map_nsmul, AddEquiv.apply_symm_apply, map_zero] using congrArg e hz

end BSDQuarticTransport
