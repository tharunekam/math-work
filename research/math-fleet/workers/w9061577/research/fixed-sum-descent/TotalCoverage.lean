import HeightToTotal

namespace W9061577.TotalCoverage
open W9061577.HeightToTotal

theorem semisums (a b c : ℤ) (x y z T u v w : ℤ)
    (hx : x=2*a+1) (hy : y=2*b+1) (hz : z=2*c+1)
    (ht : T=x+y+z) (hu : u=a+b+1) (hv : v=b+c+1) (hw : w=c+a+1)
    (hn : x^3+y^3+z^3-(x+y+z)=210768) :
    T=u+v+w ∧ x=T-2*v ∧ y=T-2*w ∧ z=T-2*u ∧
      24*(u*v*w)=T^3-T-210768 := by
  subst x y z T u v w
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  linear_combination -hn

theorem negated_product (S u v w : ℤ)
    (h : 24*(u*v*w)=S^3-S-210768) :
    24*((-u)*(-v)*(-w))=(-S)^3-(-S)+210768 := by
  linear_combination -h

theorem small_total (T u v w : ℤ) (ht : 0 ≤ T) (hlo : T ≤ 124)
    (he : |24*(u*v*w)-(T^3-T)| ≤ 210768)
    (hu : 65 ≤ |u|) (hv : 65 ≤ |v|) (hw : 65 ≤ |w|) : False := by
  have hcube : T^3 ≤ (124 : ℤ)^3 := by gcongr
  have hpos : 0 ≤ T^3 := by positivity
  have hs := abs_le.mp he
  have hlim : |24*(u*v*w)| ≤ 2117516 := by
    apply abs_le.mpr
    constructor <;> omega
  rw [abs_mul] at hlim
  have hprod : (65 : ℤ)^3 ≤ |u*v*w| := by
    rw [abs_mul, abs_mul]
    calc
      (65 : ℤ)^3 = (65*65)*65 := by norm_num
      _ ≤ (abs u * abs v) * abs w := mul_le_mul
        (mul_le_mul hu hv (by norm_num) (abs_nonneg _)) hw (by norm_num)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  norm_num at hlim hprod
  omega

theorem ordered_transfer (T u v w : ℤ) (ht : 0 ≤ T) (hb : T ≤ 185564349)
    (hs : T=u+v+w) (huv : u ≤ v) (hvw : v ≤ w)
    (he : |24*(u*v*w)-(T^3-T)| ≤ 210768)
    (hu : 65 ≤ |u|) (hv : 65 ≤ |v|) (hw : 65 ≤ |w|) :
    |T-2*u| ≤ 128000000000 ∧ |T-2*v| ≤ 128000000000 ∧ |T-2*w| ≤ 128000000000 := by
  by_cases hlo : T ≤ 124
  · exact (small_total T u v w ht hlo he hu hv hw).elim
  have h125 : 125 ≤ T := by omega
  have herr := abs_le.mp he
  have hbar := amgm_barrier T (u*v*w) (24*(u*v*w)-(T^3-T)) h125 (by omega) (by ring)
  have hsg : v < 0 ∧ 0 < w := by
    apply signs u v w huv hvw (by omega)
    rw [← hs]
    nlinarith only [hbar]
  have hug : u < 0 := by omega
  rw [abs_of_neg hug] at hu
  rw [abs_of_neg hsg.1] at hv
  have hprod : 24*(-v)*(-u)*(T+(-v)+(-u)) ≤ T^3-T+210768 := by
    have id : 24*(-v)*(-u)*(T+(-v)+(-u)) = 24*(u*v*w) := by rw [hs]; ring
    rw [id]
    omega
  have hbound := cap_down 65 T 185564349 128000000000 210768
    (by norm_num) (by omega) hb cap128
  have hheight := transfer 65 (-v) (-u) T 128000000000 210768
    (by norm_num) hv (by omega) ht (by norm_num) hprod hbound
  simp only [abs_le]
  omega

end W9061577.TotalCoverage
