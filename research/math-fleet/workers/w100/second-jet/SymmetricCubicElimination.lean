import LinearFieldCore

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace EuclideanMidpointRigidity.SymmetricCubicElimination

variable {d : ℕ}

private theorem pairing_diagonal
    (C D : Cubic d)
    (vanish : ∀ x : Space d, K C x (K D x x) = 0)
    (a x : Space d) :
    ⟪K C a x, K D x x⟫_ℝ = 0 := by
  calc
    ⟪K C a x, K D x x⟫_ℝ = ⟪K D x x, K C x a⟫_ℝ := by
      rw [K_symm C a x, real_inner_comm]
    _ = ⟪K C x (K D x x), a⟫_ℝ :=
      (K_selfAdjoint C x (K D x x) a).symm
    _ = 0 := by rw [vanish x, inner_zero_left]

private theorem pairing_cyclic
    (C D : Cubic d)
    (vanish : ∀ x : Space d, K C x (K D x x) = 0)
    (a b c e : Space d) :
    ⟪K C a b, K D c e⟫_ℝ +
      ⟪K C a c, K D b e⟫_ℝ +
      ⟪K C a e, K D b c⟫_ℝ = 0 := by
  have all := pairing_diagonal C D vanish a (b + c + e)
  have first := pairing_diagonal C D vanish a (b + c)
  have second := pairing_diagonal C D vanish a (b + e)
  have third := pairing_diagonal C D vanish a (c + e)
  have atB := pairing_diagonal C D vanish a b
  have atC := pairing_diagonal C D vanish a c
  have atE := pairing_diagonal C D vanish a e
  simp only [K_add_left, K_add_right, inner_add_left, inner_add_right,
    K_symm D c b, K_symm D e b, K_symm D e c] at all first second third
  linarith only [all, first, second, third, atB, atC, atE]

private theorem pairing_exchange
    (C D : Cubic d)
    (vanish : ∀ x : Space d, K C x (K D x x) = 0)
    (a b c e : Space d) :
    ⟪K C a b, K D c e⟫_ℝ = ⟪K D a b, K C c e⟫_ℝ := by
  have atA := pairing_cyclic C D vanish a b c e
  have atB := pairing_cyclic C D vanish b a c e
  have atC := pairing_cyclic C D vanish c a b e
  have atE := pairing_cyclic C D vanish e a b c
  simp only [K_symm C b a, K_symm C c a, K_symm C e a,
    K_symm C c b, K_symm C e b, K_symm C e c] at atB atC atE
  have comm := real_inner_comm (K D a b) (K C c e)
  linarith only [atA, atB, atC, atE, comm]

private def productTensor (C : Cubic d) :
    Space d ⊗[ℝ] Space d →ₗ[ℝ] Space d :=
  TensorProduct.lift
    ({ toFun := fun u ↦ (C.val u).toLinearMap
       map_add' := by
         intro u v
         apply LinearMap.ext
         intro w
         change K C (u + v) w = K C u w + K C v w
         exact K_add_left C u v w
       map_smul' := by
         intro r u
         apply LinearMap.ext
         intro v
         change K C (r • u) v = r • K C u v
         simp [K] } : Space d →ₗ[ℝ] Space d →ₗ[ℝ] Space d)

@[simp] private theorem productTensor_tmul (C : Cubic d) (u v : Space d) :
    productTensor C (u ⊗ₜ[ℝ] v) = K C u v := rfl

private theorem productTensor_surjective (C : Cubic d)
    (full : ∀ v : Space d, (∀ u : Space d, K C u v = 0) → v = 0) :
    Function.Surjective (productTensor C) := by
  let R : Submodule ℝ (Space d) := LinearMap.range (productTensor C)
  have orthogonalZero : Rᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    apply full v
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left]
    calc
      ⟪K C u v, w⟫_ℝ = ⟪v, K C u w⟫_ℝ := K_selfAdjoint C u v w
      _ = ⟪K C u w, v⟫_ℝ := real_inner_comm _ _
      _ = 0 := (R.mem_orthogonal v).mp hv _ ⟨u ⊗ₜ[ℝ] w, productTensor_tmul C u w⟩
  have rangeTop : R = ⊤ := by
    have twice := R.orthogonal_orthogonal
    rw [orthogonalZero, Submodule.bot_orthogonal_eq_top] at twice
    exact twice.symm
  exact LinearMap.range_eq_top.mp rangeTop

private theorem tensor_pairing
    (C D : Cubic d)
    (vanish : ∀ x : Space d, K C x (K D x x) = 0) :
    ∀ s t : Space d ⊗[ℝ] Space d,
      ⟪productTensor C s, productTensor D t⟫_ℝ =
        ⟪productTensor D s, productTensor C t⟫_ℝ := by
  intro s
  refine TensorProduct.induction_on s ?_ ?_ ?_
  · intro t
    simp only [map_zero, inner_zero_left]
  · intro a b t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp only [map_zero, inner_zero_right]
    · intro c e
      simpa only [productTensor_tmul] using pairing_exchange C D vanish a b c e
    · intro t₁ t₂ first second
      simp only [map_add, inner_add_right]
      rw [first, second]
  · intro s₁ s₂ first second t
    simp only [map_add, inner_add_left]
    rw [first t, second t]

private theorem factor_of_pairing
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (L N : P →ₗ[ℝ] Space d) (surjective : Function.Surjective L)
    (paired : ∀ s t : P, ⟪L s, N t⟫_ℝ = ⟪N s, L t⟫_ℝ) :
    ∃ A : Space d →ₗ[ℝ] Space d,
      (∀ u v : Space d, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) ∧
      ∀ s : P, A (L s) = N s := by
  have kernel : LinearMap.ker L ≤ LinearMap.ker N := by
    intro s hs
    rw [LinearMap.mem_ker] at hs ⊢
    apply ext_inner_right ℝ
    intro v
    obtain ⟨t, rfl⟩ := surjective v
    rw [inner_zero_left]
    calc
      ⟪N s, L t⟫_ℝ = ⟪L s, N t⟫_ℝ := (paired s t).symm
      _ = 0 := by rw [hs, inner_zero_left]
  let A : Space d →ₗ[ℝ] Space d :=
    ((LinearMap.ker L).liftQ N kernel).comp
      (L.quotKerEquivOfSurjective surjective).symm.toLinearMap
  have factor (s : P) : A (L s) = N s := by
    change (LinearMap.ker L).liftQ N kernel
      ((L.quotKerEquivOfSurjective surjective).symm (L s)) = N s
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨A, ?_, factor⟩
  intro u v
  obtain ⟨s, rfl⟩ := surjective u
  obtain ⟨t, rfl⟩ := surjective v
  rw [factor s, factor t]
  exact (paired s t).symm

/-- A symmetric cubic with zero radical detects every symmetric cubic through
the diagonal composition of their products. -/
theorem cubic_eq_zero_of_composed_square_eq_zero
    (C D : Cubic d)
    (full : ∀ v : Space d, (∀ u : Space d, K C u v = 0) → v = 0)
    (vanish : ∀ x : Space d, K C x (K D x x) = 0) :
    D = 0 := by
  obtain ⟨A, symmetric, factor⟩ :=
    factor_of_pairing (productTensor C) (productTensor D)
      (productTensor_surjective C full) (tensor_pairing C D vanish)
  have agree (u v : Space d) : A (K C u v) = K D u v := by
    simpa only [productTensor_tmul] using factor (u ⊗ₜ[ℝ] v)
  have mate (x : Space d) : K C x (A x) = K D x x := by
    apply ext_inner_right ℝ
    intro y
    calc
      ⟪K C x (A x), y⟫_ℝ = ⟪A x, K C x y⟫_ℝ :=
        K_selfAdjoint C x (A x) y
      _ = ⟪x, A (K C x y)⟫_ℝ := symmetric x (K C x y)
      _ = ⟪x, K D x y⟫_ℝ := congrArg (fun z : Space d ↦ ⟪x, z⟫_ℝ) (agree x y)
      _ = ⟪K D x x, y⟫_ℝ := (K_selfAdjoint D x x y).symm
  have squareZero (x : Space d) : K D x x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪K D x x, K D x x⟫_ℝ = ⟪K D x x, K C x (A x)⟫_ℝ := by rw [mate x]
      _ = ⟪K C x (K D x x), A x⟫_ℝ := (K_selfAdjoint C x (K D x x) (A x)).symm
      _ = 0 := by rw [vanish x, inner_zero_left]
  apply LinearField.cubic_eq_zero_of_diagonal_zero D
  intro x
  rw [squareZero x, inner_zero_left]


/-- With zero normal linear map, the coupled cubic identity determines its remaining
symmetric cubic tensor whenever the active cubic has zero radical. -/
theorem cubic_eq_zero_of_normal_residual_eq_zero
    (C D : Cubic d)
    (full : ∀ v : Space d, (∀ u : Space d, K C u v = 0) → v = 0)
    (residual : ∀ x : Space d,
      K C x (K D x x) - (2 : ℝ) • K D x (K C x x) = 0) :
    D = 0 := by
  have pairing (x : Space d) : ⟪K C x x, K D x x⟫_ℝ = 0 := by
    have equation := congrArg (fun z : Space d ↦ ⟪z, x⟫_ℝ) (residual x)
    simp only [inner_sub_left, real_inner_smul_left, inner_zero_left,
      K_selfAdjoint C x (K D x x) x, K_selfAdjoint D x (K C x x) x,
      real_inner_comm (K D x x) (K C x x)] at equation
    have comm := real_inner_comm (K D x x) (K C x x)
    linarith only [equation, comm]
  have differentiated (x : Space d) :
      K C x (K D x x) + K D x (K C x x) = 0 := by
    apply ext_inner_right ℝ
    intro w
    let γ : ℝ → Space d := fun t ↦ x + t • w
    have atZero : γ 0 = x := by simp [γ]
    have pathDerivative : HasDerivAt γ w 0 := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have zeroProduct (u v : Space d) : K (0 : Cubic d) u v = 0 := rfl
    have firstDerivative :
        HasDerivAt (fun t : ℝ ↦ K C (γ t) (γ t))
          (K C w x + K C x w) 0 := by
      simpa only [atZero, zeroProduct, zero_add] using
        hasDerivAt_K (hasDerivAt_const (0 : ℝ) C) pathDerivative pathDerivative
    have secondDerivative :
        HasDerivAt (fun t : ℝ ↦ K D (γ t) (γ t))
          (K D w x + K D x w) 0 := by
      simpa only [atZero, zeroProduct, zero_add] using
        hasDerivAt_K (hasDerivAt_const (0 : ℝ) D) pathDerivative pathDerivative
    have constantDerivative :
        HasDerivAt (fun t : ℝ ↦ ⟪K C (γ t) (γ t), K D (γ t) (γ t)⟫_ℝ)
          0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ pairing (γ t))
    have equation := (firstDerivative.inner ℝ secondDerivative).unique constantDerivative
    simp only [atZero, K_symm C w x, K_symm D w x,
      inner_add_left, inner_add_right] at equation
    have firstPairing :
        ⟪K C x w, K D x x⟫_ℝ = ⟪K C x (K D x x), w⟫_ℝ :=
      (K_selfAdjoint C x w (K D x x)).trans (real_inner_comm _ _)
    have secondPairing :
        ⟪K C x x, K D x w⟫_ℝ = ⟪K D x (K C x x), w⟫_ℝ :=
      (K_selfAdjoint D x (K C x x) w).symm
    simp only [firstPairing, secondPairing] at equation
    simp only [inner_add_left, inner_zero_left]
    linarith only [equation]
  apply cubic_eq_zero_of_composed_square_eq_zero C D full
  intro x
  apply ext_inner_right ℝ
  intro w
  have first := congrArg (fun z : Space d ↦ ⟪z, w⟫_ℝ) (residual x)
  have second := congrArg (fun z : Space d ↦ ⟪z, w⟫_ℝ) (differentiated x)
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at first
  simp only [inner_add_left, inner_zero_left] at second
  rw [inner_zero_left]
  linarith only [first, second]

end EuclideanMidpointRigidity.SymmetricCubicElimination
end
