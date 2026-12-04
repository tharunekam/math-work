-- Append to the frozen AnalyticCore.
open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def gammaWeight (α t : ℝ) : ℝ := t^(α-1) * Real.exp (-t)
noncomputable def gammaTest (α : ℝ) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  gammaWeight α t * P.eval (Real.exp (-t))

private theorem gammaTest_expand (α : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    gammaTest α P t = ∑ k ∈ P.support, P.coeff k *
      (t^(α-1) * Real.exp (-t) * Real.exp (-t)^k) := by
  rw [gammaTest, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [gammaWeight]
  ring

theorem gammaTest_integrable {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) :
    IntegrableOn (gammaTest α P) (Set.Ioi 0) := by
  change Integrable (fun t => gammaTest α P t) (volume.restrict (Set.Ioi 0))
  simp_rw [gammaTest_expand]
  exact integrable_finsetSum _ (fun k _ => (reference_monomial_integrable hα k).const_mul _)

theorem gammaTest_integral {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) :
    (∫ t in Set.Ioi 0, gammaTest α P t) = ∑ k ∈ P.support, P.coeff k *
      ((1 / ((k : ℝ)+1))^α * Real.Gamma α) := by
  simp_rw [gammaTest_expand]
  rw [integral_finsetSum _ (fun k _ => (reference_monomial_integrable hα k).const_mul _)]
  simp_rw [integral_const_mul, reference_monomial_moment hα]

theorem tendsto_denomination_test (D : Set ℕ) {H : ℕ} (hH : 0 < H) {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) (P : Polynomial ℝ) :
    Tendsto (fun n : ℕ => ∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ)+1))^(H⁻¹ : ℝ) * Real.exp (-((s : ℝ) / (n+1)))) *
        P.eval (Real.exp (-((s : ℝ) / (n+1)))))
      atTop (𝓝 ((c^(H⁻¹ : ℝ) / Real.Gamma (H⁻¹ : ℝ)) *
        ∫ t in Set.Ioi 0, gammaTest (H⁻¹ : ℝ) P t)) := by
  let α : ℝ := (H : ℝ)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have he : (∑ k ∈ P.support, P.coeff k * ((c * (1 / ((k : ℝ)+1)))^α)) =
      c^α / Real.Gamma α * ∫ t in Set.Ioi 0, gammaTest α P t := by
    rw [gammaTest_integral hα, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.mul_rpow hc.le (by positivity)]
    field_simp
  rw [← he]
  exact tendsto_finite_polynomial_moment _ _ _ _ P (tendsto_denomination_monomial D hH c hB)

private theorem integral_lower_on_interval (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0))
    {u v m : ℝ} (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ m)
    (hpos : ∀ t ∈ Set.Ioi 0, 0 ≤ f t) (hlow : ∀ t ∈ Set.Icc u v, m ≤ f t) :
    (v-u)*m ≤ ∫ t in Set.Ioi 0, f t := by
  have hs : Set.Icc u v ⊆ Set.Ioi 0 := fun t ht => hu.trans_le ht.1
  have hleft := setIntegral_mono_of_nonneg (μ := volume)
    (fun (_ : ℝ) (_ : _ ∈ Set.Icc u v) => hm) hlow (hf.mono_set hs)
  have hright := setIntegral_mono_set hf
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos))
    (s := Set.Icc u v) (ae_of_all _ (fun _ ht => hs ht))
  rw [setIntegral_const, Real.volume_real_Icc_of_le huv, smul_eq_mul] at hleft
  exact hleft.trans hright

/-- The central interval contributes one half of its minimum density.
The polynomial may dip below zero by at most b outside it. -/
theorem gammaTest_lower {α a b : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 1 ≤ a) (P : Polynomial ℝ)
    (hpos : ∀ t ∈ Set.Ioi 0, -b ≤ P.eval (Real.exp (-t)))
    (hcore : ∀ t ∈ Set.Icc (a+1/4) (a+3/4), 1-b ≤ P.eval (Real.exp (-t))) :
    (1/2 : ℝ) * ((a+1)^(α-1) * Real.exp (-(a+1))) - b * Real.Gamma α ≤
      ∫ t in Set.Ioi 0, gammaTest α P t := by
  let m : ℝ := (a+1)^(α-1) * Real.exp (-(a+1))
  let J : Polynomial ℝ := P + Polynomial.C b
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hpos' (t : ℝ) (ht : t ∈ Set.Ioi 0) : 0 ≤ gammaTest α J t := by
    rw [gammaTest, show J.eval (Real.exp (-t)) = P.eval (Real.exp (-t)) + b by simp [J]]
    have hg : 0 ≤ gammaWeight α t := mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    exact mul_nonneg hg (by linarith only [hpos t ht])
  have hlow (t : ℝ) (ht : t ∈ Set.Icc (a+1/4) (a+3/4)) : m ≤ gammaTest α J t := by
    have ht₀ : 0 < t := by linarith only [ha, ht.1]
    have ht₁ : t ≤ a+1 := by linarith only [ht.2]
    have hg : m ≤ gammaWeight α t :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos ht₀ ht₁ (sub_nonpos.mpr hα'))
        (Real.exp_le_exp.mpr (neg_le_neg ht₁)) (Real.exp_pos _).le
        (Real.rpow_nonneg ht₀.le _)
    have he : 1 ≤ J.eval (Real.exp (-t)) := by
      simp only [J, Polynomial.eval_add, Polynomial.eval_C]
      linarith only [hcore t ht]
    exact hg.trans (le_mul_of_one_le_right (hm.trans hg) he)
  have hb := integral_lower_on_interval (gammaTest α J) (gammaTest_integrable hα J)
    (by linarith : 0 < a+1/4) (by linarith : a+1/4 ≤ a+3/4) hm hpos' hlow
  have hg : IntegrableOn (gammaWeight α) (Set.Ioi 0) := by
    change IntegrableOn (fun t : ℝ => t^(α-1) * Real.exp (-t)) (Set.Ioi 0)
    simpa using reference_monomial_integrable hα 0
  have hgi : (∫ t in Set.Ioi 0, gammaWeight α t) = Real.Gamma α := by
    simpa [gammaWeight] using reference_monomial_moment hα 0
  have he (t : ℝ) : gammaTest α J t = gammaTest α P t + b * gammaWeight α t := by
    simp only [gammaTest, J, Polynomial.eval_add, Polynomial.eval_C]
    ring
  simp_rw [he] at hb
  rw [integral_add (gammaTest_integrable hα P) (hg.const_mul b), integral_const_mul, hgi] at hb
  dsimp [m] at hb
  linarith only [hb]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.gammaTest_integrable
#print axioms OMA.CoinAnalytic489584.gammaTest_integral
#print axioms OMA.CoinAnalytic489584.tendsto_denomination_test
#print axioms OMA.CoinAnalytic489584.gammaTest_lower
