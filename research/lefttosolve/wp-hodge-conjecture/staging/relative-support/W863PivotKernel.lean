import W863AnalyticLevelParam
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! Staged, not natively verified. Delete a pivot coordinate to obtain
an explicit finite-coordinate model of the kernel of a complex functional. -/
namespace W863NormalChart

/-- The free coordinates are precisely the indices other than the pivot.
The model is constructed by zero insertion and a rank-one correction. -/
theorem exists_pivot_kernel_model {d : ℕ}
    (L : (Fin d → ℂ) →L[ℂ] ℂ) (j : Fin d)
    (hn : L (Pi.single j 1) ≠ 0) :
    ∃ (B : ({i : Fin d // i ≠ j} → ℂ) →L[ℂ] (Fin d → ℂ))
      (P : (Fin d → ℂ) →L[ℂ] ({i : Fin d // i ≠ j} → ℂ)),
      (∀ k, L (B k) = 0) ∧ (∀ k, P (B k) = k) ∧
      (∀ y, L y = 0 → ∃ k, B k = y) := by
  classical
  let e : Fin d → ℂ := Pi.single j 1
  let w : Fin d → ℂ := (L e)⁻¹ • e
  have hne : L e ≠ 0 := hn
  have hw : L w = 1 := by
    change L ((L e)⁻¹ • e) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  let I : ({i : Fin d // i ≠ j} → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      if hi : i ≠ j then ContinuousLinearMap.proj ⟨i, hi⟩ else 0
  let P : (Fin d → ℂ) →L[ℂ] ({i : Fin d // i ≠ j} → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1
  let R : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.id ℂ (Fin d → ℂ) - L.smulRight w
  let B := R.comp I
  have hR (x : Fin d → ℂ) : R x = x - L x • w := by
    simp [R]
  have hI (k : {i : Fin d // i ≠ j} → ℂ)
      (i : {i : Fin d // i ≠ j}) : I k i.1 = k i := by
    simp [I, i.property]
  have hdecomp (y : Fin d → ℂ) : I (P y) + y j • e = y := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [I, e, Pi.single_apply]
    · simp [I, P, e, Pi.single_apply, hi, Ne.symm hi]
  have hRe : R e = 0 := by
    rw [hR]
    simp [w, smul_smul, mul_inv_cancel₀ hne]
  refine ⟨B, P, ?_, ?_, ?_⟩
  · intro k
    change L (R (I k)) = 0
    rw [hR, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  · intro k
    funext i
    change R (I k) i.1 = k i
    rw [hR]
    change I k i.1 - L (I k) * w i.1 = k i
    rw [hI]
    have hwi : w i.1 = 0 := by
      simp [w, e, Pi.single_apply, i.property, Ne.symm i.property]
    rw [hwi, mul_zero, sub_zero]
  · intro y hy
    refine ⟨P y, ?_⟩
    change R (I (P y)) = y
    calc
      R (I (P y)) = R (I (P y)) + y j • R e := by
        rw [hRe, smul_zero, add_zero]
      _ = R (I (P y) + y j • e) := by rw [map_add, map_smul]
      _ = R y := congrArg (fun x => R x) (hdecomp y)
      _ = y := by rw [hR, hy, zero_smul, sub_zero]

/-- At a regular zero with a nonzero pivot derivative, the analytic level
parametrization requires no externally supplied linear kernel model. -/
theorem exists_analytic_level_param_pivot {d : ℕ}
    (s : (Fin d → ℂ) → ℂ) (L : (Fin d → ℂ) →L[ℂ] ℂ)
    (z₀ : Fin d → ℂ) (j : Fin d)
    (hs : AnalyticAt ℂ s z₀) (hD : HasFDerivAt s L z₀)
    (hz : s z₀ = 0) (hn : L (Pi.single j 1) ≠ 0) :
    ∃ (V : Set ({i : Fin d // i ≠ j} → ℂ))
      (U : Set (Fin d → ℂ))
      (φ : ({i : Fin d // i ≠ j} → ℂ) → (Fin d → ℂ))
      (ψ : (Fin d → ℂ) → ({i : Fin d // i ≠ j} → ℂ)),
      IsOpen V ∧ IsOpen U ∧ 0 ∈ V ∧ z₀ ∈ U ∧
      φ 0 = z₀ ∧ ψ z₀ = 0 ∧
      AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ ψ z₀ ∧
      φ '' V = U ∩ {z | s z = 0} ∧
      (∀ k ∈ V, ψ (φ k) = k) ∧
      (∀ z ∈ U ∩ {z | s z = 0}, φ (ψ z) = z) := by
  let e : Fin d → ℂ := Pi.single j 1
  let w : Fin d → ℂ := (L e)⁻¹ • e
  have hne : L e ≠ 0 := hn
  have hw : L w = 1 := by
    change L ((L e)⁻¹ • e) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  obtain ⟨B, P, hB, hPB, honto⟩ := exists_pivot_kernel_model L j hn
  exact exists_analytic_level_param s L w z₀ hs hD hz hw B P hB hPB honto

end W863NormalChart
