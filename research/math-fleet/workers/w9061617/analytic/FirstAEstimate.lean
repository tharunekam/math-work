import FirstADifference
import FiniteACorrelation

/-!
The first A iterate for the log phase. On every dyadic interval of scale
`P ≤ √T` this gives the exponent-pair bound `O(P^(1/2) T^(1/6))`, with
an explicit constant and no asymptotic hypotheses. We write `T = t³`
to keep the proof of the optimized shift length purely algebraic.
-/

namespace Fleet687.ClassicalPairs
open Finset

private theorem curvature_scale_bound {p u q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hu : u=p*q^2) (hlo : p ≤ q^2) (hhi : q ≤ p) :
    (2*u/p^2+2)*(6+4/Real.sqrt (u/(4*p^3))) ≤ 56*q := by
  have square : (q/(2*p))^2 = u/(4*p^3) := by rw [hu]; field_simp [hp.ne'] <;> ring
  have hs := Real.sqrt_sq (show 0 ≤ q/(2*p) by positivity)
  rw [square] at hs
  have left : 2*u/p^2+2 ≤ 4*q^2/p := by
    apply (le_div_iff₀ hp).2
    have eq : (2*u/p^2+2)*p = 2*q^2+2*p := by
      rw [hu]
      field_simp [hp.ne'] <;> ring
    rw [eq]
    linarith
  have right : 6+4/Real.sqrt (u/(4*p^3)) ≤ 14*p/q := by
    rw [hs]
    apply (le_div_iff₀ hq).2
    have eq : (6+4/(q/(2*p)))*q=6*q+8*p := by field_simp [hp.ne',hq.ne'] <;> ring
    rw [eq]
    linarith
  calc
    _ ≤ (4*q^2/p)*(14*p/q) := mul_le_mul left right (by positivity) (by positivity)
    _ = _ := by field_simp [hp.ne',hq.ne'] <;> ring

theorem log_dyadic_one_sixth {P a b : ℕ} (hP : 1 ≤ P) (ha : P ≤ a) (hb : b ≤ 2*P)
    {t : ℝ} (ht : 0<t) (hsmall : (P:ℝ)^2 ≤ t^3) :
    ‖∑ n ∈ Icc a b, É.æ (É.Ý (t^3) n)‖^2 ≤ 116*(P:ℝ)*t := by
  have p1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have pp : 0 < (P:ℝ) := by linarith
  have t1 : 1 ≤ t := by
    by_contra! hl
    have cube := mul_pos (sub_pos.mpr hl) (show 0 < t^2+t+1 by positivity)
    have square := mul_nonneg (sub_nonneg.mpr p1) (show 0 ≤ (P:ℝ)+1 by positivity)
    nlinarith
  by_cases big : (P:ℝ) ≤ t
  · have card : ((Icc a b).card:ℝ) ≤ 2*(P:ℝ) := by
      exact_mod_cast (show (Icc a b).card ≤ 2*P by rw [Nat.card_Icc]; omega)
    have tr := (É.𝓤 (Icc a b) (É.Ý (t^3))).trans card
    have sq := mul_le_mul tr tr (norm_nonneg _) (by positivity)
    have prod := mul_le_mul_of_nonneg_left big pp.le
    nlinarith [sq,prod]
  let H := ⌈(P:ℝ)/t⌉₊
  have hH : 0<H := Nat.lt_ceil.mpr (by simpa using (div_pos pp ht))
  have hHP : H ≤ P := Nat.ceil_le.mpr ((div_le_iff₀ ht).2 (by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr t1)]))
  have hr : (P:ℝ)/t ≤ (H:ℝ) := Nat.le_ceil _
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have inv : 2*(P:ℝ)/(H:ℝ) ≤ 2*t := (div_le_iff₀ hh).2 (by nlinarith [(div_le_iff₀ ht).mp hr])
  have corr (h : ℕ) (hpos : 0<h) (hle : h<H) :
      ‖∑ n ∈ Icc a (b-h), É.æ (É.Ý (t^3) (n+h)-É.Ý (t^3) n)‖ ≤ 56*t := by
    by_cases long : a+1 ≤ b-h
    · have shift : (h:ℝ)*t < P := (lt_div_iff₀ ht).mp (Nat.lt_ceil.mp hle)
      have h1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      let q := Real.sqrt ((h:ℝ)*t^3/(P:ℝ))
      have qp : 0 < q := Real.sqrt_pos.2 (by positivity)
      have qs : q^2 = (h:ℝ)*t^3/(P:ℝ) := Real.sq_sqrt (by positivity)
      have eq : (h:ℝ)*t^3 = (P:ℝ)*q^2 := by nlinarith [(eq_div_iff pp.ne').mp qs]
      have low : (P:ℝ) ≤ q^2 := by
        have hs : (P:ℝ)*P ≤ (P:ℝ)*q^2 := by
          nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ t^3 by positivity)]
        exact le_of_mul_le_mul_left hs pp
      have sq : q^2 ≤ t^2 := by
        have hs : (P:ℝ)*q^2 ≤ (P:ℝ)*t^2 := by
          nlinarith [mul_le_mul_of_nonneg_right shift.le (sq_nonneg t)]
        exact le_of_mul_le_mul_left hs pp
      have high : q ≤ t := (sq_le_sq₀ qp.le ht.le).mp sq
      have hraw := log_correlation_bound hP ha long (show b-h+h ≤ 2*P by omega) hpos
        (show 0 < t^3 by positivity)
      have bound := curvature_scale_bound pp qp eq low (high.trans (le_of_not_ge big))
      calc
        _ ≤ _ := hraw
        _ ≤ 56*q := by simpa only [mul_assoc] using bound
        _ ≤ _ := by linarith
    · have card : ((Icc a (b-h)).card:ℝ) ≤ 1 := by
        exact_mod_cast (show (Icc a (b-h)).card ≤ 1 by rw [Nat.card_Icc]; omega)
      exact (É.𝓤 _ _).trans (card.trans (by linarith))
  have raw := finite_A_of_correlations (É.Ý (t^3)) hH hHP ha hb
    (show 0 ≤ 56*t by positivity) corr
  calc
    _ ≤ 2*(P:ℝ)*(2*(P:ℝ)/(H:ℝ)+56*t) := raw
    _ ≤ 2*(P:ℝ)*(2*t+56*t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

#print axioms log_dyadic_one_sixth
end Fleet687.ClassicalPairs
