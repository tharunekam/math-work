import W34EndpointVariation

/-! A variational inequality for integrable fourth powers, obtained from a positive mixture. -/

noncomputable section

open MeasureTheory
open W34EndpointVariation

namespace W34QuarticMixture

theorem max_fourth_le (a b : ℝ) : (max a b) ^ 4 ≤ a ^ 4 + b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    linarith [show 0 ≤ a ^ 4 by positivity]
  · rw [max_eq_left h]
    linarith [show 0 ≤ b ^ 4 by positivity]

theorem mixed_le_fourths {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 3 * b ≤ a ^ 4 + b ^ 4 := by
  let m := max a b
  have h : a ^ 3 * b ≤ m ^ 3 * m :=
    mul_le_mul (pow_le_pow_left₀ ha (le_max_left a b) _) (le_max_right a b) hb (by dsimp [m]; positivity)
  calc
    _ ≤ m ^ 3 * m := h
    _ = m ^ 4 := by ring
    _ ≤ _ := max_fourth_le a b

theorem mixture_quartic_upper {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (he1 : e ≤ 1) :
    ((1-e)*a+e*b)^4 ≤ a^4 + 4*e*(a^3*b-a^4) + 6*e^2*(a^4+b^4) := by
  let m := max a b
  let z := (1-e)*a+e*b
  have ham : a ≤ m := le_max_left _ _
  have hbm : b ≤ m := le_max_right _ _
  have hm := ha.trans ham
  have hz : 0 ≤ z := add_nonneg (mul_nonneg (sub_nonneg.mpr he1) ha) (mul_nonneg he hb)
  have hzm : z ≤ m := calc
    _ ≤ (1-e)*m+e*m := add_le_add
      (mul_le_mul_of_nonneg_left ham (sub_nonneg.mpr he1)) (mul_le_mul_of_nonneg_left hbm he)
    _ = m := by ring
  have hsq : (b-a)^2 ≤ m^2 := sq_le_sq' (by linarith) (by linarith)
  have hcoeff : z^2+2*a*z+3*a^2 ≤ 6*m^2 := by
    nlinarith only [pow_le_pow_left₀ hz hzm 2, pow_le_pow_left₀ ha ham 2,
      mul_le_mul ham hzm hz hm]
  have hrest : (b-a)^2*(z^2+2*a*z+3*a^2) ≤ m^2*(6*m^2) :=
    mul_le_mul hsq hcoeff (by positivity) (sq_nonneg _)
  have hid : z^4 = a^4 + 4*e*(a^3*b-a^4) + e^2*((b-a)^2*(z^2+2*a*z+3*a^2)) := by
    dsimp [z]
    ring
  change z^4 ≤ _
  rw [hid]
  nlinarith only [mul_le_mul_of_nonneg_left hrest (sq_nonneg e),
    mul_le_mul_of_nonneg_left (max_fourth_le a b) (show 0 ≤ 6*e^2 by positivity)]

theorem mixed_integrable {G H : ℝ → ℝ} (hG : Continuous G) (hH : Continuous H)
    (hgn : ∀ t, 0 ≤ G t) (hhn : ∀ t, 0 ≤ H t)
    (hgi : Integrable fun t : ℝ => G t ^ 4) (hhi : Integrable fun t : ℝ => H t ^ 4) :
    Integrable (fun t : ℝ => G t ^ 3 * H t) := by
  apply (hgi.add hhi).mono' ((hG.pow 3).mul hH).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖G t ^ 3 * H t‖ ≤ G t ^ 4 + H t ^ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hgn t) _) (hhn t))]
  exact mixed_le_fourths (hgn t) (hhn t)

theorem first_variation_of_minimal (G H : ℝ → ℝ) (hG : Continuous G) (hH : Continuous H)
    (hgn : ∀ t, 0 ≤ G t) (hhn : ∀ t, 0 ≤ H t)
    (hgi : Integrable fun t : ℝ => G t ^ 4) (hhi : Integrable fun t : ℝ => H t ^ 4)
    (hmin : ∀ e : ℝ, 0 < e → e ≤ 1 →
      energy G ≤ ∫ t : ℝ, ((1-e)*G t+e*H t)^4) :
    energy G ≤ ∫ t : ℝ, G t ^ 3 * H t := by
  let J := ∫ t : ℝ, G t ^ 3 * H t
  let K := 6*(energy G + energy H)
  have hK : 0 ≤ K := by
    dsimp [K, energy]
    exact mul_nonneg (by norm_num) (add_nonneg
      (integral_nonneg (fun _ => by positivity)) (integral_nonneg (fun _ => by positivity)))
  have hmi := mixed_integrable hG hH hgn hhn hgi hhi
  have hlin (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
      0 ≤ 4*(J-energy G)+e*K := by
    have hz (t : ℝ) : ((1-e)*G t+e*H t)^4 ≤ G t ^ 4 + H t ^ 4 := by
      let m := max (G t) (H t)
      have h0 := add_nonneg (mul_nonneg (sub_nonneg.mpr he1) (hgn t)) (mul_nonneg he.le (hhn t))
      have h1 : (1-e)*G t+e*H t ≤ m := calc
        _ ≤ (1-e)*m+e*m := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr he1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) he.le)
        _ = _ := by ring
      exact (pow_le_pow_left₀ h0 h1 4).trans (max_fourth_le _ _)
    have hzi : Integrable (fun t : ℝ => ((1-e)*G t+e*H t)^4) := by
      apply (hgi.add hhi).mono'
      · apply Continuous.aestronglyMeasurable
        fun_prop
      · apply Filter.Eventually.of_forall
        intro t
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ((1-e)*G t+e*H t)^4 by positivity)]
        exact hz t
    have hdi := (hmi.sub hgi).const_mul (4*e)
    have hsi := (hgi.add hhi).const_mul (6*e^2)
    have hbound := integral_mono hzi ((hgi.add hdi).add hsi)
      (fun t => mixture_quartic_upper (hgn t) (hhn t) he.le he1)
    have hsplit := integral_add (hgi.add hdi) hsi
    have hfirst := integral_add hgi hdi
    simp only [Pi.add_apply, Pi.sub_apply] at hsplit hfirst hbound
    rw [hsplit, hfirst, integral_const_mul, integral_sub hmi hgi,
      integral_const_mul, integral_add hgi hhi] at hbound
    have hvar := (hmin e he he1).trans hbound
    change energy G ≤ energy G + (4*e)*(J-energy G) + (6*e^2)*(energy G+energy H) at hvar
    have hprod : 0 ≤ e*(4*(J-energy G)+e*K) := by dsimp [K]; nlinarith only [hvar]
    exact nonneg_of_mul_nonneg_right hprod he
  by_contra! hbad
  change J < energy G at hbad
  let e := min 1 ((energy G-J)/(K+1))
  have hkp : 0 < K+1 := by linarith
  have hep : 0 < e := lt_min (by norm_num) (div_pos (sub_pos.mpr hbad) hkp)
  have he1 : e ≤ 1 := min_le_left _ _
  have hem : e*(K+1) ≤ energy G-J :=
    (le_div_iff₀ hkp).mp (min_le_right _ _)
  nlinarith [hlin e hep he1]

theorem endpoint_loss_of_mixture_min (G : ℝ → ℝ) (hG : Continuous G) (hn : ∀ t, 0 ≤ G t)
    (hi : Integrable fun t : ℝ => G t ^ 4) {h : ℝ} (hh : 0 < h)
    (hmin : ∀ e : ℝ, 0 < e → e ≤ 1 → energy G ≤ ∫ t : ℝ,
      ((1-e)*G t + e*(G ((1+h)⁻¹*t) * mask (h*((1+h)⁻¹*t))))^4) :
    3 * loss G (h/(1+h)) + (1+h)*loss G h ≤ h*energy G := by
  let H : ℝ → ℝ := fun t => G ((1+h)⁻¹*t) * mask (h*((1+h)⁻¹*t))
  have hH : Continuous H := by dsimp [H]; unfold mask; fun_prop
  have hHn (t : ℝ) : 0 ≤ H t := mul_nonneg (hn _) (mask_nonneg _)
  have hs : 0 < (1+h)⁻¹ := by positivity
  have hHi : Integrable (fun t : ℝ => H t ^ 4) := by
    apply (hi.comp_mul_left' hs.ne').mono' (hH.pow 4).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    change ‖H t ^ 4‖ ≤ G ((1+h)⁻¹*t) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ H t ^ 4 by positivity)]
    apply pow_le_pow_left₀ (hHn t)
    exact mul_le_of_le_one_right (hn _) (mask_le_one _)
  apply endpoint_loss_budget G hG hn hi hh
  simpa only [H, mul_assoc] using
    first_variation_of_minimal G H hG hH hn hHn hi hHi hmin

end W34QuarticMixture
