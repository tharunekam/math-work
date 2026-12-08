import FiniteFourierCubeSeed

/-! The input below is the unnormalized, subset-indexed sum over Fin (P+1)
in the registered higher-order Erdős 138 analytic child. The output is a
true direction-frequency subset of its original cyclic group. -/

namespace OMA.FiniteFourierCubes.Registered
open Finset OMA.FiniteFourierCubes
open scoped BigOperators

private def vertexEquiv (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun ω := univ.filter (fun i => ω i = true)
  invFun J i := decide (i ∈ J)
  left_inv ω := by
    funext i
    cases hi : ω i <;> simp [hi]
  right_inv J := by
    ext i
    simp


/-- The Boolean-vertex product has exactly one factor for every subset
of the original direction indices, pointwise before taking any mean. -/
theorem boolean_derivative_subset_product {K : Type*} [AddCommMonoid K] (n : ℕ)
    (f : K → ℝ) (h : Fin n → K) (x : K) :
    multiDerivative f h x = ∏ J : Finset (Fin n), f (x + ∑ i ∈ J, h i) := by
  classical
  unfold multiDerivative
  apply Fintype.prod_equiv (vertexEquiv n)
  intro ω
  congr 2
  change (∑ i, if ω i then h i else 0) =
    ∑ i ∈ univ.filter (fun i => ω i = true), h i
  rw [Finset.sum_filter]

/-- Boolean vertices and subsets give the same unnormalized real Gowers cube. -/
theorem cube_vertex_transport {P s : ℕ} (F : Fin (P + 1) → ℝ) :
    (∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
      ∏ ω : Fin s → Bool, F (x + ∑ i, if ω i then h i else 0)) =
    ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ i ∈ J, h i) := by
  classical
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro h _
  apply Fintype.prod_equiv (vertexEquiv s)
  intro ω
  congr 2
  change (∑ i, if ω i then h i else 0) =
    ∑ i ∈ univ.filter (fun i => ω i = true), h i
  rw [Finset.sum_filter]

private theorem normalized (p n : ℕ) [NeZero p]
    (F : ZMod p → (Fin n → ZMod p) → ℝ) :
    (𝔼 x, 𝔼 h, F x h) = ((p:ℝ)^(n+1))⁻¹ * ∑ x, ∑ h, F x h := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,div_eq_mul_inv,← Finset.sum_mul,pow_succ,mul_inv_rev]
  ring

noncomputable def empiricalDensity (M : ℕ) (ψ : ℕ → Fin 2) : ℝ :=
  (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M

noncomputable def empiricalBalance (M P : ℕ) (ψ : ℕ → Fin 2)
    (x : Fin (P+1)) : ℝ :=
  if 1 ≤ x.val ∧ x.val ≤ M then
    (if ψ x.val = 0 then 1 else 0) - empiricalDensity M ψ
  else 0

private theorem empirical_balance_bound (M P : ℕ) (ψ : ℕ → Fin 2)
    (hm : 0 < M) (x : Fin (P+1)) : |empiricalBalance M P ψ x| ≤ 1 := by
  have card : ((Icc 1 M).filter (fun t => ψ t = 0)).card ≤ M :=
    (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have lo : 0 ≤ empiricalDensity M ψ := by unfold empiricalDensity; positivity
  have hi : empiricalDensity M ψ ≤ 1 := by
    unfold empiricalDensity
    exact (div_le_one (by exact_mod_cast hm : (0:ℝ) < M)).mpr (by exact_mod_cast card)
  unfold empiricalBalance
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- On the actual empirical signal no hypotheses on column models, unproved
regularity, or correlations on derived distributions are required. The
threshold α/2 controls both original density and squared amplitude. -/
theorem original_registered_frequency_seed {P n M k : ℕ} (ψ : ℕ → Fin 2)
    (hm : 0 < M) :
    let F := empiricalBalance M P ψ
    let α : ℝ := (1 / (4096 * ((k+1 : ℕ) : ℝ)^3 * (2:ℝ)^k))^(2^(n+2):ℕ)
    ¬((∑ x : Fin (P+1), ∑ h : Fin (n+2) → Fin (P+1),
      ∏ J : Finset (Fin (n+2)), F (x + ∑ i ∈ J, h i)) <
        ((P+1 : ℕ) : ℝ)^(n+2+1) * α) →
    ∃ (ξ : (Fin n → ZMod (P+1)) → AddChar (ZMod (P+1)) ℂ)
        (A : Finset (Fin n → ZMod (P+1))),
      α/2 * (Fintype.card (Fin n → ZMod (P+1)) : ℝ) ≤ A.card ∧
      ∀ t ∈ A, α/2 ≤ Complex.normSq (fourierCoeff (fun x =>
        (multiDerivative (fun z : ZMod (P+1) => F z) t x : ℂ)) (ξ t)) := by
  classical
  intro F α bad
  let f : ZMod (P+1) → ℝ := fun z => F z
  apply cube_direct_frequency_seed n f (fun x => empirical_balance_bound M P ψ hm x)
    (by dsimp [α]; positivity)
  rw [normalized, cube_vertex_transport (P := P) (s := n+2) F, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    α * _ = _ * α := mul_comm _ _
    _ ≤ _ := le_of_not_gt bad

end OMA.FiniteFourierCubes.Registered
