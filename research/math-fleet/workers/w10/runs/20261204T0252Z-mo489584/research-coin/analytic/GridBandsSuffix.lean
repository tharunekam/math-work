-- Append after CellBoundSuffix.
open Filter
open scoped Topology

namespace OMA.CoinAnalytic489584

noncomputable def denomBand (D : Set ℕ) (r W : ℕ) : Finset ℕ :=
  (denomPrefix D (2*r*W)).filter (fun s => r*W < s)

theorem mem_denomBand {D : Set ℕ} {r W s : ℕ} :
    s ∈ denomBand D r W ↔ s ∈ D ∧ r*W < s ∧ s ≤ 2*r*W := by
  simp only [denomBand, Finset.mem_filter, mem_denomPrefix]
  tauto

/-- Finite count of the r adjacent width-W cells inside (rW,2rW]. -/
theorem sum_cells_le_band (D : Set ℕ) (r W : ℕ) :
    (∑ a ∈ Finset.Ico r (2*r), (denomCell D a W).card) ≤ (denomBand D r W).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z : Σ _a : ℕ, ℕ => z.2)
  · rintro ⟨a,s⟩ hs
    obtain ⟨ha, ht⟩ := Finset.mem_sigma.mp hs
    obtain ⟨hr, ha'⟩ := Finset.mem_Ico.mp ha
    obtain ⟨hd, hl, hu⟩ := mem_denomCell.mp ht
    exact mem_denomBand.mpr ⟨hd, (Nat.mul_le_mul_right W hr).trans_lt hl,
      hu.trans (Nat.mul_le_mul_right W ha')⟩
  · rintro ⟨a,s⟩ hs ⟨b,t⟩ ht hst
    change s = t at hst
    subst t
    have ha := mem_denomCell.mp (Finset.mem_sigma.mp hs).2
    have hb := mem_denomCell.mp (Finset.mem_sigma.mp ht).2
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · have hx := Nat.mul_le_mul_right W (show a+1 ≤ b from h)
        exact False.elim ((not_lt_of_ge (ha.2.2.trans hx)) hb.2.1)
      · exact h
      · have hx := Nat.mul_le_mul_right W (show b+1 ≤ a from h)
        exact False.elim ((not_lt_of_ge (hb.2.2.trans hx)) ha.2.1)
    subst b
    rfl

theorem lower_denomBand (D : Set ℕ) {α K : ℝ} (hα : α ≤ 1) (hK : 0 ≤ K)
    {r W : ℕ} (hr : 0 < r)
    (hcells : ∀ a ∈ Finset.Ico r (2*r), K * (W:ℝ)^α * ((a:ℝ)+1)^(α-1) ≤
      ((denomCell D a W).card : ℝ)) :
    (K * (2 : ℝ)^(α-1)) * (W : ℝ)^α * (r:ℝ)^α ≤ (denomBand D r W).card := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let A := K * (W:ℝ)^α * (2*(r:ℝ))^(α-1)
  have hf (a : ℕ) (ha : a ∈ Finset.Ico r (2*r)) :
      A ≤ ((denomCell D a W).card : ℝ) := by
    have ha' : (a:ℝ)+1 ≤ 2*(r:ℝ) := by exact_mod_cast (show a+1 ≤ 2*r from (Finset.mem_Ico.mp ha).2)
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (a:ℝ)+1) ha'
      (sub_nonpos.mpr hα)
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg W) α))).trans
      (hcells a ha)
  have hn : (Finset.Ico r (2*r)).card = r := by rw [Nat.card_Ico]; omega
  calc
    _ = (r:ℝ)*A := by
      dsimp [A]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr'.le, Real.rpow_sub_one hr'.ne']
      field_simp
    _ = ∑ _a ∈ Finset.Ico r (2*r), A := by simp [hn]
    _ ≤ ∑ a ∈ Finset.Ico r (2*r), ((denomCell D a W).card : ℝ) := Finset.sum_le_sum hf
    _ ≤ (denomBand D r W).card := by exact_mod_cast sum_cells_le_band D r W

/-- The cell index selected by an integer numerator sum z produces
strictly negative offsets with magnitude between W and 3W. -/
theorem grid_target_cell_bounds {D : Set ℕ} {z s W : ℕ} (hW : 0 < W)
    (hs : s ∈ denomCell D (z/W+2) W) : s ∈ D ∧ z+W ≤ s ∧ s ≤ z+3*W := by
  obtain ⟨hd, hl, hu⟩ := mem_denomCell.mp hs
  have hquot := Nat.div_mul_le_self z W
  have hrem := Nat.mod_lt z hW
  have hdiv := Nat.mod_add_div z W
  have hdiv' : z % W + z / W * W = z := by simpa [Nat.mul_comm] using hdiv
  constructor
  · exact hd
  · constructor <;> nlinarith only [hl, hu, hquot, hrem, hdiv']

private theorem grid_target_index {q r W : ℕ} (_hW : 0 < W) {w : Fin q → ℕ}
    (hw : ∀ i, w i ≤ 2*r*W) : (∑ i, w i)/W + 3 ≤ (2*q+3)*r ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  have hs : (∑ i, w i) ≤ (2*q*r)*W := by
    calc
      _ ≤ ∑ _i : Fin q, 2*r*W := Finset.sum_le_sum (fun i _ => hw i)
      _ = _ := by simp; ring
  have hq : (∑ i, w i)/W ≤ 2*q*r := by
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hs)
  exact Or.inl (by nlinarith only [hq, show 1 ≤ r by omega])

/-- The r-dependence of the denominator lower cancels the q-fold numerator
lower exactly when α=1/(q+1). -/
theorem grid_scale_cancellation (q : ℕ) {u v W r : ℝ} (hW : 0 < W) (hr : 0 < r) :
    let α : ℝ := ((q+1 : ℕ) : ℝ)⁻¹
    (u*W^α*r^α)^q * (v*W^α*r^(α-1)) = (u^q*v)*W := by
  dsimp only
  let α : ℝ := ((q+1 : ℕ) : ℝ)⁻¹
  have hw : (W^α)^(q+1) = W := Real.rpow_inv_natCast_pow hW.le (by omega)
  have hrr : (r^α)^(q+1) = r := Real.rpow_inv_natCast_pow hr.le (by omega)
  change (u*W^α*r^α)^q * (v*W^α*r^(α-1)) = (u^q*v)*W
  rw [Real.rpow_sub_one hr.ne']
  calc
    _ = (u^q*v)*(W^α)^(q+1)*((r^α)^(q+1)/r) := by ring
    _ = _ := by rw [hw, hrr, div_self hr.ne', mul_one]

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_denomBand
#print axioms OMA.CoinAnalytic489584.sum_cells_le_band
#print axioms OMA.CoinAnalytic489584.lower_denomBand
#print axioms OMA.CoinAnalytic489584.grid_target_cell_bounds
#print axioms OMA.CoinAnalytic489584.grid_scale_cancellation
