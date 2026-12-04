import W34GroupSigned
import W34GroupFourier

/-!
# Character transform of signed triple counts

All transforms are finite, with no normalization; the sign convention is +χ.
The full pointwise B3 identity is transformed as an identity of finite sums.
-/

open scoped BigOperators ComplexConjugate

namespace W34SignedTransform

open W34GroupSigned W34GroupFourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem sum_fiber_character {P : Type*} (T : Finset P) (v : P → G)
    (χ : AddChar G ℂ) :
    (∑ x : G, ((T.filter (fun p => v p=x)).card : ℂ) * χ x) =
      ∑ p ∈ T, χ (v p) := by
  classical
  calc
    _ = ∑ x : G, ∑ p ∈ T, if v p=x then χ x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p ∈ T, ∑ x : G, if v p=x then χ x else 0 := Finset.sum_comm
    _ = _ := by simp

theorem sum_indicator_character (B : Finset G) (χ : AddChar G ℂ) :
    (∑ x : G, ((indicator B x : ℤ) : ℂ) * χ x) = amplitude B χ := by
  classical
  calc
    _ = ∑ x : G, if x ∈ B then χ x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ B <;> simp [indicator, hx]
    _ = _ := by simp [amplitude]

theorem signed_fiber_transform (A : Finset G) (χ : AddChar G ℂ) :
    (∑ x : G, ((tripleFiber A x).card : ℂ) * χ x) =
      amplitude A χ * amplitude A χ * conj (amplitude A χ) := by
  unfold tripleFiber
  rw [sum_fiber_character]
  simp only [signedValue, amplitude, Finset.sum_product, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ y ∈ A, ∑ x ∈ A, ∑ z ∈ A, χ x * χ y * conj (χ z) := Finset.sum_comm
    _ = ∑ y ∈ A, ∑ z ∈ A, ∑ x ∈ A, χ x * χ y * conj (χ z) := by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem doubled_image_transform {A : Finset G} (hB3 : IsB3 A)
    (χ : AddChar G ℂ) :
    amplitude (doubledImage A) χ =
      amplitude A (χ+χ) * conj (amplitude A χ) := by
  unfold amplitude doubledImage
  rw [Finset.sum_image (doubled_sub_injOn hB3)]
  simp only [Finset.sum_product, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj, AddChar.add_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem signed_spectral_identity {A : Finset G} (hB3 : IsB3 A)
    (χ : AddChar G ℂ) :
    amplitude A χ * amplitude A χ * conj (amplitude A χ) =
      2*amplitude (signedSupport A) χ - amplitude A (χ+χ)*conj (amplitude A χ)
        + (2*(A.card : ℂ)-2)*amplitude A χ := by
  let c : ℂ := 2*(A.card : ℂ)-2
  calc
    _ = ∑ x : G, (2*((indicator (signedSupport A) x : ℤ) : ℂ)
        - ((indicator (doubledImage A) x : ℤ) : ℂ) + c*((indicator A x : ℤ) : ℂ))*χ x := by
      rw [← signed_fiber_transform]
      apply Finset.sum_congr rfl
      intro x _
      apply congrArg (fun a : ℂ => a * χ x)
      dsimp only [c]
      exact_mod_cast signed_fiber_indicator_identity hB3 x
    _ = 2*(∑ x : G, ((indicator (signedSupport A) x : ℤ) : ℂ)*χ x)
        - (∑ x : G, ((indicator (doubledImage A) x : ℤ) : ℂ)*χ x)
        + c*(∑ x : G, ((indicator A x : ℤ) : ℂ)*χ x) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_indicator_character, sum_indicator_character, sum_indicator_character,
        doubled_image_transform hB3]

theorem perfect_order_identity {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) :
    2*(Fintype.card G : ℝ) = (A.card : ℝ)^3-(A.card : ℝ)^2+2*(A.card : ℝ) := by
  have h := signed_spectral_identity hB3 (0 : AddChar G ℂ)
  rw [hS, zero_add, amplitude_zero, amplitude_zero, Finset.card_univ] at h
  have hc : (2:ℂ)*(Fintype.card G : ℂ) =
      (A.card : ℂ)^3-(A.card : ℂ)^2+2*(A.card : ℂ) := by
    simp only [map_natCast] at h
    linear_combination -h
  exact_mod_cast hc

theorem perfect_recurrence {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) {χ : AddChar G ℂ}
    (hχ : χ ≠ 0) (hnz : amplitude A χ ≠ 0) :
    power A (χ+χ) = (power A χ-(2*(A.card : ℝ)-2))^2 := by
  have h0 : amplitude (Finset.univ : Finset G) χ = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  have h := signed_spectral_identity hB3 χ
  rw [hS, h0] at h
  have hq : (power A χ : ℂ) = amplitude A χ * conj (amplitude A χ) := by
    rw [power, pow_two, Complex.norm_mul_self_eq_normSq, Complex.mul_conj]
  have he : amplitude A (χ+χ) * conj (amplitude A χ) =
      -(amplitude A χ * ((power A χ-(2*(A.card : ℝ)-2) : ℝ) : ℂ)) := by
    push_cast
    rw [hq]
    linear_combination h
  have hn : ‖amplitude A (χ+χ)‖ * ‖amplitude A χ‖ =
      ‖amplitude A χ‖ * |power A χ-(2*(A.card : ℝ)-2)| := by
    simpa only [norm_mul, norm_neg, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs] using congrArg (fun z : ℂ => ‖z‖) he
  have hc : ‖amplitude A (χ+χ)‖ = |power A χ-(2*(A.card : ℝ)-2)| := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hnz)
    exact hn.trans (mul_comm _ _)
  change ‖amplitude A (χ+χ)‖^2 = _
  rw [hc, sq_abs]

end W34SignedTransform
