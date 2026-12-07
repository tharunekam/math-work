import Mathlib

namespace Fleet661

theorem dispersion_vandermonde_three (a b c C q : ℤ)
    (ha : q^2 ∣ a^2-C) (hb : q^2 ∣ b^2-C) (hc : q^2 ∣ c^2-C) :
    q^2 ∣ (b-a)*(c-a)*(c-b) := by
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  rcases hc with ⟨w, hw⟩
  have hba : b^2-a^2 = q^2*(v-u) := by linear_combination hv - hu
  have hca : c^2-a^2 = q^2*(w-u) := by linear_combination hw - hu
  refine ⟨(b-a)*(w-u)-(c-a)*(v-u), ?_⟩
  calc
    (b-a)*(c-a)*(c-b) = (b-a)*(c^2-a^2)-(c-a)*(b^2-a^2) := by ring
    _ = q^2*((b-a)*(w-u)-(c-a)*(v-u)) := by rw [hca,hba]; ring

theorem dispersion_vandermonde_four (a b c d C q : ℤ)
    (ha : q^2 ∣ a^2-C) (hb : q^2 ∣ b^2-C)
    (hc : q^2 ∣ c^2-C) (hd : q^2 ∣ d^2-C) :
    q^4 ∣ (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) := by
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  rcases hc with ⟨w, hw⟩
  rcases hd with ⟨z, hz⟩
  have hba : b^2-a^2 = q^2*(v-u) := by linear_combination hv - hu
  have hca : c^2-a^2 = q^2*(w-u) := by linear_combination hw - hu
  have hda : d^2-a^2 = q^2*(z-u) := by linear_combination hz - hu
  have hbb : b*(b^2-C)-a*(a^2-C) = q^2*(b*v-a*u) := by rw [hv,hu]; ring
  have hcc : c*(c^2-C)-a*(a^2-C) = q^2*(c*w-a*u) := by rw [hw,hu]; ring
  have hdd : d*(d^2-C)-a*(a^2-C) = q^2*(d*z-a*u) := by rw [hz,hu]; ring
  refine ⟨(b-a)*((w-u)*(d*z-a*u)-(z-u)*(c*w-a*u)) -
    (c-a)*((v-u)*(d*z-a*u)-(z-u)*(b*v-a*u)) +
    (d-a)*((v-u)*(c*w-a*u)-(w-u)*(b*v-a*u)), ?_⟩
  calc
    (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) =
      (b-a)*((c^2-a^2)*(d*(d^2-C)-a*(a^2-C))-(d^2-a^2)*(c*(c^2-C)-a*(a^2-C))) -
      (c-a)*((b^2-a^2)*(d*(d^2-C)-a*(a^2-C))-(d^2-a^2)*(b*(b^2-C)-a*(a^2-C))) +
      (d-a)*((b^2-a^2)*(c*(c^2-C)-a*(a^2-C))-(c^2-a^2)*(b*(b^2-C)-a*(a^2-C))) := by ring
    _ = _ := by rw [hba,hca,hda,hbb,hcc,hdd]; ring

theorem dispersion_far_gap (u v x y W L : ℝ)
    (hL : 0 < L) (hu : L ≤ u) (hv : L ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ W^2) (hY : y ≤ W^2)
    (he : x+u^2 = y+v^2) :
    |u-v| ≤ W^2/(2*L) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*L)).2
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    have hp : (v-u)*(v+u) = x-y := by nlinarith [he]
    have hm := mul_le_mul_of_nonneg_left
      (show 2*L ≤ v+u by linarith) (sub_nonneg.mpr huv)
    nlinarith [hp,hm]
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hp : (u-v)*(u+v) = y-x := by nlinarith [he]
    have hm := mul_le_mul_of_nonneg_left
      (show 2*L ≤ u+v by linarith) (sub_nonneg.mpr hvu)
    nlinarith [hp,hm]

theorem elliptic_triple_double_polynomial (x y : ℚ)
    (h : y^2 = x^3-576*x) :
    (3*x^2-576)^2-8*x*y^2 = (x^2+576)^2 ∧
    (3*x^2-576)^2-8*x*y^2+96*y^2 = ((x+24)^2-1152)^2 ∧
    (3*x^2-576)^2-8*x*y^2-96*y^2 = ((x-24)^2-1152)^2 := by
  constructor
  · linear_combination (-8*x)*h
  constructor
  · linear_combination (96-8*x)*h
  · linear_combination (-96-8*x)*h

theorem elliptic_triple_first_certificate :
    (70:ℤ)^2+1249^2 = 25*70^2+1201^2 ∧
    25*70^2+1201^2 = 49*70^2+1151^2 := by norm_num

end Fleet661
