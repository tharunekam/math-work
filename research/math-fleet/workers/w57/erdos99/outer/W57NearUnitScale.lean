import W57NearUnitLens

namespace W57.NearUnitLens

/-- At every inverse-diameter scale with coefficient greater than `2√3`, the
common-chord discount eventually exceeds the entire boundary term per site. -/
theorem eventually_discount {C : ℝ} (hC : 2*Real.sqrt 3 < C) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, 0 ≤ C/D ∧ C/D ≤ 1/20 ∧
      2*D+2*radius < lensDrop (C/D)*D^2 := by
  have hr : 0 < radius := by unfold radius; positivity
  have hsq : radius^2 = 1/3 := by
    unfold radius
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hprod : radius * (2*Real.sqrt 3) = 2 := by
    unfold radius
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hCp : 0 < C := lt_trans (by positivity) hC
  have hrat : 2/C < radius := (div_lt_iff₀ hCp).mpr (hprod ▸ mul_lt_mul_of_pos_left hC hr)
  let b := (2/C+radius)/2
  have hb₁ : 2/C < b := by dsimp [b]; linarith
  have hb₂ : b < radius := by dsimp [b]; linarith
  have hb : 0 < b := lt_trans (by positivity) hb₁
  have hbsq := (sq_lt_sq₀ hb.le hr.le).mpr hb₂
  let u := min (1/20 : ℝ) ((1/3-b^2)/3)
  have hu : 0 < u := lt_min (by norm_num) (by linarith only [hbsq,hsq])
  have hgain : 0 < b*C-2 := by linarith only [(div_lt_iff₀ hCp).mp hb₁]
  refine ⟨max 160 (max (C/u) (1+2*radius/(b*C-2))),?_⟩
  intro D hD
  have h1 : (160 : ℝ) ≤ D := (le_max_left _ _).trans hD
  have h2 := (le_max_left (C/u) (1+2*radius/(b*C-2))).trans ((le_max_right _ _).trans hD)
  have h3 := (le_max_right (C/u) (1+2*radius/(b*C-2))).trans ((le_max_right _ _).trans hD)
  have hDp : 0 < D := by linarith
  have hδ : 0 ≤ C/D := by positivity
  have hδu : C/D ≤ u := (div_le_iff₀ hDp).mpr (by
    linarith only [(div_le_iff₀ hu).mp h2])
  have hsmall : C/D ≤ 1/20 := hδu.trans (min_le_left _ _)
  have hslack := hδu.trans (min_le_right (1/20 : ℝ) ((1/3-b^2)/3))
  have hc : b ≤ chord (1+C/D) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hslack,mul_nonneg hδ (show 0 ≤ 1-C/D by linarith)]
  have hbnd := (mul_le_mul_of_nonneg_right hc hδ).trans (lensDrop_lower hδ)
  have hmul := mul_le_mul_of_nonneg_right hbnd (sq_nonneg D)
  have heq : b*(C/D)*D^2 = b*C*D := by field_simp <;> ring
  rw [heq] at hmul
  have hfrac : 2*radius/(b*C-2) < D := by linarith only [h3]
  have hend := (div_lt_iff₀ hgain).mp hfrac
  exact ⟨hδ,hsmall,(by nlinarith only [hend] : 2*D+2*radius < b*C*D).trans_le hmul⟩

/-- A graph obeying the geometric budget must have more than twice as many short edges
as vertices at every inverse-diameter scale above `2√3`, eventually uniformly in `n`. -/
theorem eventually_edges_above_twice {C : ℝ} (hC : 2*Real.sqrt 3 < C) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ n e : ℝ, 0 < n →
      ((3*n-e)*lensDrop (C/D)*D^2 ≤ n*(2*D+2*radius)) → 2*n < e := by
  obtain ⟨D₀,hD₀⟩ := eventually_discount hC
  refine ⟨D₀,?_⟩
  intro D hD n e hn hbudget
  obtain ⟨hδ,_,hgap⟩ := hD₀ D hD
  exact more_than_two_edges_of_discount hn hδ hbudget hgap

#print axioms eventually_discount
#print axioms eventually_edges_above_twice

end W57.NearUnitLens
