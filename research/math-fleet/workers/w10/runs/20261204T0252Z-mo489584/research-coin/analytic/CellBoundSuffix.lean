-- Append after ReferenceBoundSuffix.
open MeasureTheory Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def denomCell (D : Set ℕ) (a W : ℕ) : Finset ℕ :=
  (denomPrefix D ((a+1)*W)).filter (fun s => a*W < s)

theorem mem_denomCell {D : Set ℕ} {a W s : ℕ} :
    s ∈ denomCell D a W ↔ s ∈ D ∧ a*W < s ∧ s ≤ (a+1)*W := by
  simp only [denomCell, Finset.mem_filter, mem_denomPrefix]
  tauto

private theorem test_le_cell (D : Set ℕ) (a n : ℕ) (α : ℝ) (P : Polynomial ℝ)
    (hupper : ∀ z ∈ Set.Icc (0 : ℝ) 1, P.eval z ≤ 1)
    (hoff : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (z ≤ Real.exp (-((a : ℝ) + 1)) ∨ Real.exp (-(a : ℝ)) ≤ z) → P.eval z ≤ 0) :
    (∑ s ∈ denomPrefix D ((n+1)^2),
      ((1 / ((n : ℝ)+1))^α * Real.exp (-((s : ℝ) / (n+1)))) *
        P.eval (Real.exp (-((s : ℝ) / (n+1))))) ≤
      ((1 / ((n : ℝ)+1))^α * Real.exp (-(a : ℝ))) * (denomCell D a (n+1)).card := by
  classical
  let A := denomPrefix D ((n+1)^2)
  let C := denomCell D a (n+1)
  let v : ℝ := (1 / ((n : ℝ)+1))^α
  let z (s : ℕ) : ℝ := Real.exp (-((s : ℝ) / (n+1)))
  have hw : 0 < (n : ℝ) + 1 := by positivity
  have hv : 0 ≤ v := Real.rpow_nonneg (by positivity) _
  have hunit (s : ℕ) : z s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  change (∑ s ∈ A, v * z s * P.eval (z s)) ≤ (v * Real.exp (-(a : ℝ))) * C.card
  calc
    _ ≤ ∑ s ∈ A, if s ∈ C then v * Real.exp (-(a : ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      by_cases hc : s ∈ C
      · rw [if_pos hc]
        have hl : (a : ℝ)*((n : ℝ)+1) ≤ s := by
          exact_mod_cast (mem_denomCell.mp hc).2.1.le
        have hz := Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hw).mpr hl))
        exact (mul_le_of_le_one_right (mul_nonneg hv (hunit s).1) (hupper _ (hunit s))).trans
          (mul_le_mul_of_nonneg_left hz hv)
      · rw [if_neg hc]
        have hd := (mem_denomPrefix.mp hs).1
        have ho : z s ≤ Real.exp (-((a : ℝ)+1)) ∨ Real.exp (-(a : ℝ)) ≤ z s := by
          by_cases hlow : a*(n+1) < s
          · have hu : (a+1)*(n+1) < s := by
              by_contra! hn
              exact hc (mem_denomCell.mpr ⟨hd, hlow, hn⟩)
            have hur : ((a : ℝ)+1)*((n : ℝ)+1) ≤ s := by exact_mod_cast hu.le
            exact Or.inl (Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hw).mpr hur)))
          · have hlr : (s : ℝ) ≤ (a : ℝ)*((n : ℝ)+1) := by exact_mod_cast (Nat.le_of_not_gt hlow)
            exact Or.inr (Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ hw).mpr hlr)))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv (hunit s).1) (hoff _ (hunit s) ho)
    _ = ∑ _s ∈ A.filter (· ∈ C), v * Real.exp (-(a : ℝ)) := by rw [Finset.sum_filter]
    _ ≤ ∑ _s ∈ C, v * Real.exp (-(a : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact (Finset.mem_filter.mp hs).2
      · intro _ _ _
        exact mul_nonneg hv (Real.exp_pos _).le
    _ = _ := by simp [mul_comm]

/-- A single positive constant is valid for every fixed cell. Only the
eventual threshold depends on its index. -/
theorem eventual_denomCell_lower (D : Set ℕ) {H : ℕ} (hH : 0 < H)
    {c : ℝ} (hc : 0 < c)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix D H n).card : ℝ) - c * (n : ℝ)| ≤ C + ε * (n : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ)+1)^(H⁻¹ : ℝ) * ((a : ℝ)+1)^((H⁻¹ : ℝ)-1) ≤
        (denomCell D a (n+1)).card := by
  let α : ℝ := (H : ℝ)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hα' : α ≤ 1 := by
    dsimp [α]
    rw [← one_div]
    exact (div_le_one (by positivity)).mpr hH'
  let κ := c^α / Real.Gamma α
  have hΓ := Real.Gamma_pos_of_pos hα
  have hκ : 0 < κ := div_pos (Real.rpow_pos_of_pos hc α) hΓ
  refine ⟨κ / (8 * Real.exp 1), by positivity, ?_⟩
  intro a ha
  let b : ℝ := a
  have hb : 1 ≤ b := by
    change (1 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha
  let M := (b+1)^(α-1) * Real.exp (-(b+1))
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := M / (8 * Real.Gamma α)
  have hδ : 0 < δ := div_pos hM (by positivity)
  obtain ⟨P, hp⟩ := exists_moment_window_minorant
    (l := Real.exp (-(b+1))) (a := Real.exp (-(b+3/4))) (b := Real.exp (-(b+1/4)))
    (h := Real.exp (-b)) (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_exp.mpr (by linarith)) hδ
  have hunit (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hlow := gammaTest_lower hα hα' hb P (b := 2*δ) (fun t ht => by
    have hw := (hp _ (hunit t ht.le)).1.1
    linarith only [hw]) (fun t ht => by
    have ht' : 0 ≤ t := by linarith only [hb, ht.1]
    have hz := (hp _ (hunit t ht')).2.2
      ⟨Real.exp_le_exp.mpr (neg_le_neg ht.2), Real.exp_le_exp.mpr (neg_le_neg ht.1)⟩
    exact hz)
  have hcost : (2*δ)*Real.Gamma α = M/4 := by
    dsimp [δ]
    field_simp
    <;> ring
  change (1/2 : ℝ) * M - (2*δ)*Real.Gamma α ≤ _ at hlow
  rw [hcost] at hlow
  have hpint : M/4 ≤ ∫ t in Set.Ioi 0, gammaTest α P t := by linarith only [hlow]
  have hlim := tendsto_denomination_test D hH hc hB P
  have hlt : κ*M/8 < κ * ∫ t in Set.Ioi 0, gammaTest α P t := by
    have h := mul_le_mul_of_nonneg_left hpint hκ.le
    nlinarith only [h, mul_pos hκ hM]
  have hf := (tendsto_order.mp hlim).1 _ hlt
  filter_upwards [hf] with n hn
  have hu := test_le_cell D a n α P (fun z hz => (hp z hz).1.2) (fun z hz => (hp z hz).2.1)
  have hrow := hn.le.trans hu
  let W : ℝ := (n : ℝ) + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hcancel : (1/W)^α * W^α = 1 := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/W) hW.le, one_div_mul_cancel hW.ne', Real.one_rpow]
  have he : Real.exp (-(b+1)) = Real.exp (-b) / Real.exp 1 := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hmul : 0 ≤ W^α / Real.exp (-b) := by positivity
  change κ/(8 * Real.exp 1) * W^α * (b+1)^(α-1) ≤ ((denomCell D a (n+1)).card : ℝ)
  calc
    _ = (κ*M/8) * (W^α / Real.exp (-b)) := by
      dsimp [M]
      rw [he]
      field_simp
      <;> ring
    _ ≤ (((1/W)^α * Real.exp (-b)) * (denomCell D a (n+1)).card) * (W^α / Real.exp (-b)) :=
      mul_le_mul_of_nonneg_right hrow hmul
    _ = _ := by
      rw [show (((1/W)^α * Real.exp (-b)) * (denomCell D a (n+1)).card) *
          (W^α / Real.exp (-b)) =
          ((1/W)^α * W^α) * (denomCell D a (n+1)).card *
          (Real.exp (-b) / Real.exp (-b)) by ring,
        hcancel, div_self (Real.exp_ne_zero _)]
      ring

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_denomCell
#print axioms OMA.CoinAnalytic489584.eventual_denomCell_lower
