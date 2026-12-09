import Mathlib

namespace Erdos552

/-- A near-square incidence budget forces a large three-walk total. -/
theorem exceptional_tail_endgame (d h w : ℝ)
    (hd : 0 ≤ d) (hbound : (h+1)*(h+2) ≤ d)
    (hlower : (h+2)*d-((h+1)*d-1)-(h+2)*(h+1)/2 ≤ w) :
    d/2+1 ≤ w := by
  nlinarith only [hbound, hlower]

/-- Packing after accounting for multiplicities of deleted incidences. -/
theorem intrinsic_repair_packing (e l b mu delta M : ℝ)
    (he : 0 ≤ e) (hl : 0 ≤ l) (hle : l ≤ e) (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hM1 : 2*mu-1 ≤ M) (hM2 : delta+1 ≤ M)
    (hp : e^2 ≤ b*((2*mu-1)*e+(delta-2*mu+2)*l)) : l ≤ b*M := by
  have hsum : (2*mu-1)*e+(delta-2*mu+2)*l ≤ M*e := by
    have h1 := mul_le_mul_of_nonneg_right hM1 (sub_nonneg.mpr hle)
    have h2 := mul_le_mul_of_nonneg_right hM2 hl
    nlinarith only [h1,h2]
  rcases eq_or_lt_of_le he with hz | hpos
  · have hn := mul_nonneg hb hM
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hsum hb
    have h4 : e*e ≤ (b*M)*e := by
      calc
        e*e = e^2 := by ring
        _ ≤ b*((2*mu-1)*e+(delta-2*mu+2)*l) := hp
        _ ≤ b*(M*e) := h3
        _ = (b*M)*e := by ring
    have h5 : e ≤ b*M := by
      by_contra! hbad
      exact (not_lt_of_ge h4) (mul_lt_mul_of_pos_right hbad hpos)
    exact hle.trans h5

/-- Combine the intrinsic repair packing and heavy-row bounds. -/
theorem exceptional_repair_endgame (m f b M k t P : ℝ)
    (hk : 0 ≤ k) (hM : 0 ≤ M+1)
    (hm : m-f ≤ b*(M+1)) (hb : b*k ≤ P*t) :
    (m-f)*k ≤ P*(M+1)*t := by
  calc
    (m-f)*k ≤ (b*(M+1))*k := mul_le_mul_of_nonneg_right hm hk
    _ = (b*k)*(M+1) := by ring
    _ ≤ (P*t)*(M+1) := mul_le_mul_of_nonneg_right hb hM
    _ = P*(M+1)*t := by ring

end Erdos552

#print axioms Erdos552.exceptional_tail_endgame
#print axioms Erdos552.intrinsic_repair_packing
#print axioms Erdos552.exceptional_repair_endgame
