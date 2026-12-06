import SymmetricCubicElimination

/- The differentiated transport identity for the divisible polar in the real
rank-one midpoint symbol. The source theorem and its hypotheses use the native
cubic operations of LinearFieldCore. -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter

namespace EuclideanMidpointRigidity.RankOneTransport

variable {d : ℕ}

private theorem product_smul_coeff (s : ℝ) (D : Cubic d) (x y : Space d) :
    K (s • D) x y = s • K D x y := rfl

private theorem product_smul_right (s : ℝ) (C : Cubic d) (x y : Space d) :
    K C x (s • y) = s • K C x y := (C.val x).map_smul s y

/-- The original native obstruction factors by the real covector when its
polar quadratic is divisible by that covector. -/
theorem factored_obstruction (C D : Cubic d) (a H : Space d)
    (J : Space d →L[ℝ] Cubic d)
    (rankOne : ∀ w, J w = ⟪a,w⟫_ℝ • D)
    (polar : ∀ v, ⟪a,K C v v⟫_ℝ = ⟪a,v⟫_ℝ * ⟪H,v⟫_ℝ) (x : Space d) :
    obstruction C J x = ⟪a,x⟫_ℝ •
      ((2 : ℝ) • K C x (K D x x) + (5 * ⟪H,x⟫_ℝ) • K D x x -
        (4 : ℝ) • K D x (K C x x)) := by
  simp only [obstruction, rankOne, product_smul_coeff, product_smul_right, polar,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

private theorem diagonal_derivative (C : Cubic d) (x w : Space d)
    (γ : ℝ → Space d) (hγ : HasDerivAt γ w 0) (atZero : γ 0 = x) :
    HasDerivAt (fun t ↦ K C (γ t) (γ t)) (K C w x + K C x w) 0 := by
  have zeroProduct (u v : Space d) : K (0 : Cubic d) u v = 0 := rfl
  simpa only [atZero, zeroProduct, zero_add] using
    hasDerivAt_K (hasDerivAt_const (0 : ℝ) C) hγ hγ

private theorem differentiated_pairing (C D : Cubic d) (H : Space d)
    (paired : ∀ x : Space d,
      5 * ⟪H,x⟫_ℝ * ⟪K D x x,x⟫_ℝ = 2 * ⟪K C x x,K D x x⟫_ℝ)
    (x w : Space d) :
    5 * ⟪H,w⟫_ℝ * ⟪K D x x,x⟫_ℝ +
      15 * ⟪H,x⟫_ℝ * ⟪K D x x,w⟫_ℝ =
      4 * (⟪K C x (K D x x),w⟫_ℝ + ⟪K D x (K C x x),w⟫_ℝ) := by
  let γ : ℝ → Space d := fun t ↦ x + t • w
  have atZero : γ 0 = x := by simp [γ]
  have dγ : HasDerivAt γ w 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have dC := diagonal_derivative C x w γ dγ atZero
  have dD := diagonal_derivative D x w γ dγ atZero
  have dH : HasDerivAt (fun t ↦ ⟪H,γ t⟫_ℝ) ⟪H,w⟫_ℝ 0 := by
    simpa only [inner_zero_left, zero_add, add_zero] using
      (hasDerivAt_const (0 : ℝ) H).inner ℝ dγ
  have left := ((hasDerivAt_const (0 : ℝ) (5 : ℝ)).mul dH).mul (dD.inner ℝ dγ)
  have right := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).mul (dC.inner ℝ dD)
  have same : (fun t : ℝ ↦ 2 * ⟪K C (γ t) (γ t), K D (γ t) (γ t)⟫_ℝ) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ 5 * ⟪H,γ t⟫_ℝ * ⟪K D (γ t) (γ t),γ t⟫_ℝ) :=
    Filter.Eventually.of_forall fun t ↦ (paired (γ t)).symm
  have h := (left.congr_of_eventuallyEq same).unique right
  have first :
      ⟪K C x w,K D x x⟫_ℝ = ⟪K C x (K D x x),w⟫_ℝ :=
    (K_selfAdjoint C x w (K D x x)).trans (real_inner_comm _ _)
  have second :
      ⟪K C x x,K D x w⟫_ℝ = ⟪K D x (K C x x),w⟫_ℝ :=
    (K_selfAdjoint D x (K C x x) w).symm
  have mixed :
      ⟪K D x w,x⟫_ℝ = ⟪K D x x,w⟫_ℝ :=
    (K_selfAdjoint D x w x).trans (real_inner_comm _ _)
  simp only [atZero, K_symm C w x, K_symm D w x, inner_add_left, inner_add_right,
    Pi.mul_apply, Function.comp_apply, first, second, mixed, zero_mul, mul_zero,
    zero_add, add_zero] at h
  linarith only [h]

/-- The native cofactor equation implies the vector transport law used in
the real rank-one symbol classification. -/
theorem transport_of_divisible_polar (C D : Cubic d) (H : Space d)
    (residual : ∀ x : Space d,
      (2 : ℝ) • K C x (K D x x) + (5 * ⟪H,x⟫_ℝ) • K D x x -
        (4 : ℝ) • K D x (K C x x) = 0) (x : Space d) :
    (6 : ℝ) • K C x (K D x x) =
      (5 * ⟪K D x x,x⟫_ℝ) • H + (10 * ⟪H,x⟫_ℝ) • K D x x := by
  have paired (v : Space d) :
      5 * ⟪H,v⟫_ℝ * ⟪K D v v,v⟫_ℝ = 2 * ⟪K C v v,K D v v⟫_ℝ := by
    have h := congrArg (fun u : Space d ↦ ⟪u,v⟫_ℝ) (residual v)
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left,
      K_selfAdjoint C v (K D v v) v, K_selfAdjoint D v (K C v v) v] at h
    have comm := real_inner_comm (K D v v) (K C v v)
    linarith only [h,comm]
  apply ext_inner_right ℝ
  intro w
  have h := congrArg (fun u : Space d ↦ ⟪u,w⟫_ℝ) (residual x)
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left] at h
  have differentiated := differentiated_pairing C D H paired x w
  simp only [inner_add_left, real_inner_smul_left]
  linarith only [h,differentiated]

/-- For a zero polar cofactor the preceding transport and full support remove
the remaining cubic from the native vector equation. -/
theorem zero_of_zero_cofactor (C D : Cubic d)
    (full : ∀ v : Space d, (∀ u : Space d, K C u v = 0) → v = 0)
    (residual : ∀ x : Space d,
      (2 : ℝ) • K C x (K D x x) - (4 : ℝ) • K D x (K C x x) = 0) :
    D = 0 := by
  apply SymmetricCubicElimination.cubic_eq_zero_of_composed_square_eq_zero C D full
  intro x
  have hr (v : Space d) :
      (2 : ℝ) • K C v (K D v v) + (5 * ⟪(0 : Space d),v⟫_ℝ) • K D v v -
        (4 : ℝ) • K D v (K C v v) = 0 := by
    simpa only [inner_zero_left,mul_zero,zero_smul,add_zero] using residual v
  have h := transport_of_divisible_polar C D 0 hr x
  have hs : (6 : ℝ) • K C x (K D x x) = 0 := by
    simpa only [inner_zero_left, mul_zero, zero_smul, smul_zero, add_zero] using h
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

end EuclideanMidpointRigidity.RankOneTransport
end
