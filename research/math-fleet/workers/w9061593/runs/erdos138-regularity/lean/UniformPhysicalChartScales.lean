import Mathlib

namespace E138Regularity.PhysicalProbeSampling

/-- The ordinary finite cut of a Bohr window has a positive scale depending
only on its prescribed denominator once the ambient prime is twice as large. -/
theorem ordinary_window_uniform_density {P D : ℕ} (dp : 0<D) (room : 2*D ≤ P) :
    1/(2*(D:ℝ)) ≤ ((P/D:ℕ):ℝ)/P := by
  let L := P/D
  have pp : 0<P := by omega
  have lp : 0<L := Nat.div_pos (by omega) dp
  have dL : D ≤ D*L := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left D (show 1≤L by omega))
  have rem := Nat.mod_lt P dp
  have partition : P%D+D*L=P := Nat.mod_add_div _ _
  have twice : P ≤ 2*(D*L) := by omega
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast pp)).mpr
  have real : (P:ℝ) ≤ 2*((D:ℝ)*L) := by exact_mod_cast twice
  change 1*(P:ℝ) ≤ (L:ℝ)*(2*D)
  calc
    1*(P:ℝ) = P := one_mul _
    _ ≤ 2*((D:ℝ)*L) := real
    _ = _ := by ring

/-- Quantities for the greedy original frequency cover have uniform positive
lower bounds in the ambient modulus. These bounds can be used in every
remainder with the same chosen input density. -/
theorem uniform_physical_chart_scales {N p : ℕ} (np : 0<N) (large : 1024*N^14 ≤ p)
    {δ e μ τ : ℝ} (dp : 0<δ) (small : δ≤1/32) (ep : 0<e) (mp : 0<μ) (tp : 0<τ) :
    let κ := ((p/(512*N^14):ℕ):ℝ)/p
    let κ₀ := 1/(1024*(N:ℝ)^14)
    let r := (κ/4)*(τ/2)
    let r₀ := (κ₀/4)*(τ/2)
    let H₀ := (3*κ₀/8)*((δ^8192/4)*(μ/2))
    let V₀ := r₀/2
    let Γ₀ := (e/16)^4096*(r₀^2/128)^2
    0<H₀ ∧ 0<V₀ ∧ 0<Γ₀ ∧ r₀≤r ∧
    H₀≤(3*κ/8)*((δ^8192/4)*(μ/2)) ∧
    V₀≤(1-8*δ^4194304)*r ∧ Γ₀≤(e/16)^4096*(r^2/128)^2 := by
  intro κ κ₀ r r₀ H₀ V₀ Γ₀
  have lower := ordinary_window_uniform_density (D:=512*N^14) (P:=p) (by positivity)
    (by simpa only [←Nat.mul_assoc] using large)
  have den : 2*((512*N^14:ℕ):ℝ)=1024*(N:ℝ)^14 := by push_cast; ring
  have kc : κ₀≤κ := by
    dsimp only [κ₀,κ]
    rw [←den]
    exact lower
  have kp : 0<κ₀ := by dsimp only [κ₀]; positivity
  have rp : 0<r₀ := by dsimp only [r₀]; positivity
  have rcap : r₀≤r := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right kc (by norm_num)) (by positivity)
  have d1 : δ≤1 := by linarith only [small]
  have powered : δ^4194304≤δ := by
    rw [show 4194304=4194303+1 by norm_num,pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ dp.le d1 (n:=4194303)) dp.le
  have keep : (1:ℝ)/2 ≤ 1-8*δ^4194304 := by linarith only [small,powered]
  refine ⟨by dsimp only [H₀]; positivity,by dsimp only [V₀]; positivity,
    by dsimp only [Γ₀]; positivity,rcap,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left kc (by norm_num)) (by norm_num)
  · have gain := mul_le_mul keep rcap rp.le (by linarith only [keep])
    dsimp only [V₀]
    linarith only [gain]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ rp.le rcap 2) (by norm_num)) 2) (by positivity)

end E138Regularity.PhysicalProbeSampling
