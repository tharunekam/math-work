import Mathlib

namespace Erdos552

/-- Scalar form of the diagonal and all-ones commutator. -/
theorem srg_dispersion_entry (li lj b mu : ℝ) :
    -mu * (li - lj) - (lj - li) * b = (li - lj) * (b - mu) := by
  ring

theorem srg_dispersion_nonedge (N k E P : ℝ)
    (hN : 0 < N) (hk : 4*k ≤ N) (hP : 0 ≤ P)
    (h : N*P ≤ 2*N*k*E + 2*k*P) : P ≤ 4*k*E := by
  have hb := mul_nonneg (sub_nonneg.mpr hk) hP
  by_contra! hn
  have hc := mul_pos hN (sub_pos.mpr hn)
  nlinarith only [h, hb, hc]

theorem srg_dispersion_variance (N d a k E V W : ℝ)
    (hN : 0 < N) (hd : 0 < d) (ha : 0 ≤ a)
    (hk : 0 ≤ k) (hka : k ≤ a*d) (hE : 0 ≤ E)
    (hV : d^2*V ≤ 4*W) (hW : N*W ≤ 4*k^2*E) :
    N*V ≤ 16*a^2*E := by
  have hp : 0 ≤ a*d+k := by positivity
  have hs : k^2 ≤ (a*d)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hka) hp]
  have h1 := mul_le_mul_of_nonneg_left hV hN.le
  have h2 := mul_le_mul_of_nonneg_right hs hE
  by_contra! hn
  have h3 := mul_pos (show 0 < d^2 by positivity) (sub_pos.mpr hn)
  nlinarith only [h1, hW, h2, h3]

theorem srg_dispersion_mode (N d a E V h T : ℝ)
    (hN : 0 < N) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hV : N*V ≤ 16*a^2*E) (hh : h ≤ 2*V)
    (hT : T ≤ 8*a*d*h) : N*T ≤ 256*a^3*d*E := by
  have h1 := mul_le_mul_of_nonneg_left hh hN.le
  have h2 := mul_le_mul_of_nonneg_left hT hN.le
  have h3 := mul_le_mul_of_nonneg_left
    (show N*h ≤ 32*a^2*E by linarith only [h1, hV])
    (show 0 ≤ 8*a*d by positivity)
  nlinarith only [h2, h3]

theorem srg_dispersion_amplification (N d a k E T : ℝ)
    (hN : 0 < N) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hk : 0 ≤ k) (hka : k ≤ a*d) (hE : 0 ≤ E)
    (hT : 0 ≤ T) (hdN : d^2 ≤ N)
    (hmode : N*T ≤ 256*a^3*d*E)
    (hgap : N*d ≤ 4*a*(E+3*k*T)) :
    N*d ≤ 4*a*(1+768*a^4)*E := by
  have h1 := mul_le_mul_of_nonneg_left hmode (show 0 ≤ 3*a*d by positivity)
  have h2 := mul_le_mul_of_nonneg_right hka (show 0 ≤ 3*N*T by positivity)
  have h3 := mul_le_mul_of_nonneg_left hdN (show 0 ≤ 768*a^4*E by positivity)
  have hb : 3*k*T ≤ 768*a^4*E := by
    by_contra! hn
    have h4 := mul_pos hN (sub_pos.mpr hn)
    nlinarith only [h1,h2,h3,h4]
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*a by positivity)
  nlinarith only [hc,hgap]

end Erdos552

#print axioms Erdos552.srg_dispersion_entry
#print axioms Erdos552.srg_dispersion_nonedge
#print axioms Erdos552.srg_dispersion_variance
#print axioms Erdos552.srg_dispersion_mode
#print axioms Erdos552.srg_dispersion_amplification
