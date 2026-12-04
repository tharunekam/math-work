import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-sided scale window for symmetric products with padded zero offsets. -/
namespace JSP550Window

open Finset
noncomputable section

private theorem root_mul_card_le_sum {k : ℕ} (z : Fin k → ℝ) {A : ℝ} (hk : 0 < k)
    (hA : 0 < A) (hz : ∀ i, 0 < z i) (heq : A^k = ∏ i, z i) :
    A*(k:ℝ) ≤ ∑ i, z i := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have h := Real.geom_mean_le_arith_mean (univ : Finset (Fin k)) (fun _ => 1) z
    (by intro i hi; norm_num) (by simpa using hkr) (fun i _ => (hz i).le)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [← heq, Real.pow_rpow_inv_natCast hA.le hk.ne'] at h
  exact (le_div_iff₀ hkr).mp h

/-- X and H represent the squared center and squared largest offset. Each
c i is a squared positive offset or zero padding, so there are exactly k
factors. Two applications of AM–GM bound the squared scale in a window of H. -/
theorem amgm_window {k : ℕ} (c : Fin k → ℝ) {X H t A : ℝ}
    (hk : 0 < k) (ht : 0 < t) (ht1 : t < 1) (hX : 0 < X) (hH : H < X)
    (hc : ∀ i, 0 ≤ c i) (hcH : ∀ i, c i ≤ H) (hsum : 0 < ∑ i, c i)
    (hA : 0 < A) (heq : A^k = ∏ i, (X-t*c i)/(X-c i)) :
    1 < A ∧
    (∑ i, c i)*(1-t)/((k:ℝ)*(A-1)) < X ∧
    X ≤ (∑ i, c i)*(1-t)/((k:ℝ)*(A-1)) + H := by
  let f := fun i : Fin k => (X-t*c i)/(X-c i)
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have den : ∀ i, 0 < X-c i := fun i => sub_pos.mpr ((hcH i).trans_lt hH)
  have dt : ∀ i, t*c i ≤ c i := fun i => by
    simpa using mul_le_mul_of_nonneg_right ht1.le (hc i)
  have num : ∀ i, 0 < X-t*c i := fun i => by linarith [den i, dt i]
  have hf : ∀ i, 0 < f i := fun i => div_pos (num i) (den i)
  have hf1 : ∀ i, 1 ≤ f i := fun i => (one_le_div₀ (den i)).mpr (by linarith [dt i])
  have hi1 : ∀ i, (f i)⁻¹ ≤ 1 := fun i => (inv_le_one₀ (hf i)).mpr (hf1 i)
  have hupper : ∀ i, f i * (X-H) ≤ (X-H) + c i*(1-t) := by
    intro i
    have hid : (f i-1)*(X-c i) = c i*(1-t) := by
      dsimp [f]; field_simp [(den i).ne']; ring
    have h := mul_le_mul_of_nonneg_left
      (show X-H ≤ X-c i by linarith [hcH i]) (sub_nonneg.mpr (hf1 i))
    nlinarith [h, hid]
  have hlower : ∀ i, (f i)⁻¹ * X ≤ X - c i*(1-t) := by
    intro i
    have hid : (1-(f i)⁻¹)*(X-t*c i) = c i*(1-t) := by
      change (1-((X-t*c i)/(X-c i))⁻¹)*(X-t*c i) = _
      rw [inv_div, sub_mul, one_mul, div_mul_cancel₀ _ (num i).ne']
      ring
    have h := mul_le_mul_of_nonneg_left
      (show X-t*c i ≤ X by linarith [mul_nonneg ht.le (hc i)]) (sub_nonneg.mpr (hi1 i))
    nlinarith [h, hid]
  have ha := root_mul_card_le_sum f hk hA hf heq
  have hai := root_mul_card_le_sum (fun i => (f i)⁻¹) hk (inv_pos.mpr hA)
    (fun i => inv_pos.mpr (hf i)) (by rw [inv_pow, Finset.prod_inv_distrib]; exact congrArg Inv.inv heq)
  have hu := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hupper i)
  have hl := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hlower i)
  rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  rw [← sum_mul, sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  set B := (∑ i, c i)*(1-t)
  have hB : 0 < B := mul_pos hsum (sub_pos.mpr ht1)
  have hi : B ≤ (1-A⁻¹)*X*k := by
    have h := mul_le_mul_of_nonneg_right hai hX.le
    dsimp [B]; nlinarith
  have hAi : A⁻¹ < 1 := by
    by_contra! ha'
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha') hX.le) hkr.le
    linarith
  have hA1 : 1 < A := (inv_lt_one₀ hA).mp hAi
  have hpos := mul_pos hkr (sub_pos.mpr hA1)
  refine ⟨hA1, (div_lt_iff₀ hpos).mpr ?_, ?_⟩
  · calc
      B < A*B := by simpa only [one_mul] using mul_lt_mul_of_pos_right hA1 hB
      _ ≤ A*((1-A⁻¹)*X*k) := mul_le_mul_of_nonneg_left hi hA.le
      _ = X*((k:ℝ)*(A-1)) := by field_simp [hA.ne']
  · apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ hpos).mpr
    have h := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hH.le)
    dsimp [B]
    nlinarith [h, hu]

/-- Each positive squared offset occurs once, with zero padding to length k.
The result equals the paired consecutive-product polynomial at a nonzero x. -/
def symmetricProduct {k : ℕ} (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  x^k * ∏ i, (1-c i/x^2)

private theorem paired_equation {k : ℕ} (c : Fin k → ℝ) {x r α : ℝ}
    (hx : 0 < x) (hr : 0 < r) (hc : ∀ i, c i < x^2)
    (h : symmetricProduct c (r*x) = α^k*symmetricProduct c x) :
    (α/r)^k = ∏ i, (x^2-(1/r^2)*c i)/(x^2-c i) := by
  have hn (i) : 0 < 1-c i/x^2 := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hx)).mpr (hc i))
  have hd : 0 < ∏ i, (1-c i/x^2) := prod_pos fun i _ => hn i
  have hi (i) : (x^2-(1/r^2)*c i)/(x^2-c i) =
      (1-c i/(r*x)^2)/(1-c i/x^2) := by
    field_simp [hx.ne', hr.ne', (sub_pos.mpr (hc i)).ne', (hn i).ne']
  simp_rw [hi]
  rw [prod_div_distrib, div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hr.ne') hd.ne').mpr
  unfold symmetricProduct at h
  rw [mul_pow] at h
  apply mul_right_cancel₀ (pow_ne_zero k hx.ne')
  calc
    α^k * (∏ i, (1-c i/x^2)) * x^k = α^k*(x^k * ∏ i, (1-c i/x^2)) := by ring
    _ = _ := by rw [← h]; ring

/-- For the paired polynomial equation of the search, the exact scale
variable V uses the mean squared offset, r-1/r, and the root gap α-r. -/
theorem symmetric_product_window {k : ℕ} (c : Fin k → ℝ) {x h r α : ℝ}
    (hk : 0 < k) (hx : 0 < x) (hh : h^2 < x^2) (hr : 1 < r)
    (hc : ∀ i, 0 ≤ c i) (hcH : ∀ i, c i ≤ h^2) (hsum : 0 < ∑ i, c i)
    (hα : 0 < α) (heq : symmetricProduct c (r*x) = α^k * symmetricProduct c x) :
    let V := ((∑ i, c i)/(k:ℝ))*(r-1/r)/(α-r)
    r < α ∧ V < x^2 ∧ x^2 ≤ V+h^2 := by
  have hrp := zero_lt_one.trans hr
  have ht : 0 < 1/r^2 := by positivity
  have ht1 : 1/r^2 < 1 := (div_lt_one (sq_pos_of_pos hrp)).mpr (by nlinarith)
  have hw := amgm_window c hk ht ht1 (sq_pos_of_pos hx) hh hc hcH hsum (div_pos hα hrp)
    (paired_equation c hx hrp (fun i => (hcH i).trans_lt hh) heq)
  obtain ⟨hA, hl, hu⟩ := hw
  have hgap := (one_lt_div₀ hrp).mp hA
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hv : (∑ i, c i)*(1-1/r^2)/((k:ℝ)*(α/r-1)) =
      ((∑ i, c i)/(k:ℝ))*(r-1/r)/(α-r) := by
    field_simp [hrp.ne', hkr.ne', (sub_pos.mpr hA).ne', (sub_pos.mpr hgap).ne']
  exact ⟨hgap, hv ▸ hl, hv ▸ hu⟩

#print axioms amgm_window
#print axioms symmetric_product_window

end
end JSP550Window
