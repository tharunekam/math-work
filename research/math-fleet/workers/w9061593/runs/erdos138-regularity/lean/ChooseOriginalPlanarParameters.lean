import OriginalPlanarNumericBudget

namespace E138Regularity.PhysicalProbeSampling
open E138Regularity.Higher

noncomputable def originalPlanarIterations (η : ℝ) : ℕ := max 1 (Nat.clog 4 ⌈η⁻¹⌉₊)

theorem original_planar_iteration_budget (η : ℝ) (hp : 0<η) :
    1≤originalPlanarIterations η ∧ 1≤η*(4:ℝ)^originalPlanarIterations η := by
  refine ⟨le_max_left _ _,?_⟩
  have discrete : ⌈η⁻¹⌉₊≤4^originalPlanarIterations η :=
    (Nat.le_pow_clog (by decide : 1<4) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))
  have actual : η⁻¹≤(4:ℝ)^originalPlanarIterations η :=
    (Nat.le_ceil _).trans (by exact_mod_cast discrete)
  simpa only [mul_inv_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_left actual hp.le

/-- Explicit stages Q=64J, M=Q^mJ, T=128MJQ^m pay for the entire
finite family of genuine affine modes. The combined chord error is π/8. -/
theorem original_planar_phase_parameters (m J : ℕ) (jp : 0<J) :
    let Q := 64*J
    let M := Q^m*J
    let T := 128*M*J*Q^m
    0<Q ∧ 0<T ∧ Q^m*J≤M ∧
    ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1 := by
  intro Q M T
  have qpos : 0<Q := Nat.mul_pos (by decide) jp
  have mpos : 0<M := Nat.mul_pos (pow_pos qpos _) jp
  have tpos : 0<T := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) mpos) jp) (pow_pos qpos m)
  have jr : 0<(J:ℝ) := by exact_mod_cast jp
  have qr : 0<(Q:ℝ) := by exact_mod_cast qpos
  have mr : 0<(M:ℝ) := by exact_mod_cast mpos
  refine ⟨qpos,tpos,le_rfl,?_⟩
  have first : ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)=Real.pi/16 := by
    dsimp only [Q]
    push_cast
    field_simp [jr.ne'] <;> ring
  have second : (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))=Real.pi/16 := by
    dsimp only [T]
    push_cast
    field_simp [mr.ne',jr.ne',qr.ne'] <;> ring
  rw [first,second]
  linarith only [Real.pi_lt_four]

noncomputable def originalPlanarMinimumSide (δ : ℝ) : ℕ :=
  max 2 (max ⌈16/δ⌉₊ ⌈8192/δ^3⌉₊)

noncomputable def originalPlanarDriftFactor (δ : ℝ) : ℕ := max 24 ⌈192/δ⌉₊

theorem original_planar_minimum_side (δ : ℝ) (hp : 0<δ) (l : ℕ)
    (room : 12*originalPlanarMinimumSide δ≤l) :
    let J := l/12
    let C := originalPlanarDriftFactor δ
    2≤J ∧ 12*J≤l ∧ l≤24*J ∧ 16≤δ*(J:ℝ) ∧ 16≤δ*(J:ℝ)*J ∧
      8192≤δ^3*(J:ℝ)*J ∧ 24≤C ∧ 192≤δ*C := by
  intro J C
  have can : originalPlanarMinimumSide δ≤J := by dsimp only [J]; omega
  have two : 2≤J := (le_max_left _ _).trans can
  have j1 : 1≤(J:ℝ) := by exact_mod_cast (show 1≤J by omega)
  have hx : ⌈16/δ⌉₊≤J := ((le_max_left _ _).trans (le_max_right 2 _)).trans can
  have ha : ⌈8192/δ^3⌉₊≤J := ((le_max_right _ _).trans (le_max_right 2 _)).trans can
  have hc : ⌈192/δ⌉₊≤C := le_max_right _ _
  have height : 16≤δ*(J:ℝ) := by
    have h : 16/δ≤(J:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hx)
    rw [div_le_iff₀ hp] at h
    simpa only [mul_comm] using h
  have area : 8192≤δ^3*(J:ℝ) := by
    have h : 8192/δ^3≤(J:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha)
    rw [div_le_iff₀ (pow_pos hp 3)] at h
    simpa only [mul_comm] using h
  have pay : 192≤δ*(C:ℝ) := by
    have h : 192/δ≤(C:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc)
    rw [div_le_iff₀ hp] at h
    simpa only [mul_comm] using h
  refine ⟨two,by dsimp only [J]; omega,by dsimp only [J] at two ⊢; omega,height,?_,?_,le_max_left _ _,pay⟩
  · exact height.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left j1
      (show 0≤δ*(J:ℝ) by positivity))
  · exact area.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left j1
      (show 0≤δ^3*(J:ℝ) by positivity))

end E138Regularity.PhysicalProbeSampling
