import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K]

def minusNihoExponent (m t : ℕ) : ℕ := (2^m-1)*t-1

theorem power_pred_div (s : ℕ) (hs : 0 < s) (x : K) (hx : x≠0) :
    x^(s-1) = x^s/x := by
  apply (eq_div_iff hx).mpr
  rw [← pow_succ, Nat.sub_add_cancel hs]

theorem minus_niho_power (m t : ℕ) (hm : 0 < m) (ht : 0 < t) (x : K) (hx : x≠0) :
    x^minusNihoExponent m t = ((x^(2^m))/x)^t / x := by
  have hq : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hs : 0 < 2^m-1 := by omega
  unfold minusNihoExponent
  rw [power_pred_div _ (Nat.mul_pos hs ht) x hx, pow_mul,
    power_pred_div _ (by omega : 0 < 2^m) x hx]

theorem minus_niho_on_subfield {m t : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (x : K)
    (hfix : x^(2^m)=x) : x^minusNihoExponent m t=x⁻¹ := by
  by_cases hx : x=0
  · subst x
    have hq : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hs : 3 ≤ (2^m-1)*t := by
      calc
        3 ≤ 2^m-1 := by omega
        _ ≤ (2^m-1)*t := Nat.le_mul_of_pos_right _ ht
    have hd : minusNihoExponent m t≠0 := by unfold minusNihoExponent; omega
    rw [zero_pow hd,inv_zero]
  · rw [minus_niho_power m t (by omega) ht x hx, hfix, div_self hx, one_pow, one_div]

variable [CharP K 2]

theorem trace_one_coordinate_nonzero (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    x≠0 ∧ x+1≠0 := by
  constructor
  · intro h
    subst x
    rw [zero_pow (pow_ne_zero m (by decide : (2:ℕ)≠0)),zero_add] at htr
    exact zero_ne_one htr
  · intro h
    have hx : x = 1 := CharTwo.add_eq_zero.mp h
    rw [h, hx, one_pow] at htr
    exact one_ne_zero htr

theorem trace_one_conjugate (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    (x+1)^(2^m)=x := by
  rw [add_pow_char_pow,one_pow,htr,CharTwo.add_cancel_right]

omit [CharP K 2] in
theorem trace_one_dickson_product (w : K) (hw : w≠0) (t : ℕ) :
    (w^2+1)*((w^2)^t + ((w^2)⁻¹)^t/(w^2)) =
      (w+w⁻¹)*(w^(2*t+1)+(w^(2*t+1))⁻¹) := by
  have hcomm : (w^2)^t = (w^t)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have he : w^(2*t+1) = (w^t)^2*w := by
    rw [pow_succ w (2*t), pow_mul, hcomm]
  simp only [he, inv_pow, hcomm]
  have ht : w^t≠0 := pow_ne_zero _ hw
  field_simp [hw, ht]

theorem trace_one_minus_niho_derivative {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (x w : K)
    (htr : x^(2^m)=x+1) (hw : w^2=(x+1)/x) :
    (x+1)^minusNihoExponent m t+x^minusNihoExponent m t =
      (w+w⁻¹)*(w^(2*t+1)+(w^(2*t+1))⁻¹) := by
  obtain ⟨hx,hy⟩ := trace_one_coordinate_nonzero m x htr
  have hwp : w≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hw
    exact (div_ne_zero hy hx) hw.symm
  have hratio : x/(x+1)=(w^2)⁻¹ := by rw [hw,inv_div]
  have hmul : w^2*x=x+1 := (eq_div_iff hx).mp hw
  have hrec : x⁻¹ = w^2+1 := by
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx,add_mul,hmul,one_mul,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [minus_niho_power m t hm ht (x+1) hy, minus_niho_power m t hm ht x hx,
    trace_one_conjugate m x htr,htr,hratio,← hw,← trace_one_dickson_product w hwp]
  calc
    ((w^2)⁻¹)^t/(x+1)+(w^2)^t/x = x⁻¹*((w^2)^t+((w^2)⁻¹)^t/(w^2)) := by
      rw [← hmul]
      field_simp
      ring
    _ = _ := by rw [hrec]

end MathFleet.W23.A401119
