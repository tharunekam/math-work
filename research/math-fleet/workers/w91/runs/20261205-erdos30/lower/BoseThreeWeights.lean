import HermiteTail
import OneOmissionScalar

/-! Normalize the three surviving weights of the Bose one-omission sum. -/

namespace W91.BoseThreeWeights

open W91.HermiteNodes W91.HermiteTail W91.OneOmissionScalar

variable {K : Type*} [Field K]

noncomputable def siteWeight (x : K) (r i : ℕ) : K :=
  ∏ j ∈ (Finset.range (2*r+1)).erase i, (-x^j)

private theorem full_weight (x : K) (r : ℕ) :
    (∏ j ∈ Finset.range (2*r+1), (-x^j)) = -x^(r*(2*r+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega,
      Finset.prod_range_succ,Finset.prod_range_succ,ih]
    have he : (r+1)*((2*r+1)+1+1) = r*(2*r+1) + (2*r+1) + ((2*r+1)+1) := by ring
    rw [he,pow_add x (r*(2*r+1)+(2*r+1)) ((2*r+1)+1),
      pow_add x (r*(2*r+1)) (2*r+1)]
    ring

private theorem siteWeight_mul (x : K) (r i : ℕ) (hi : i<2*r+1) :
    siteWeight x r i * x^i = x^(r*(2*r+1)) := by
  have he := Finset.prod_erase_mul (Finset.range (2*r+1)) (fun j => -x^j)
    (Finset.mem_range.mpr hi)
  rw [full_weight] at he
  change siteWeight x r i * (-x^i) = -x^(r*(2*r+1)) at he
  linear_combination -he

private theorem inverse_tail (w : K) {r i j : ℕ} (hw : w^(r+2)=1)
    (hw0 : w≠0) (hij : i+j=r+2) : w^i = (w⁻¹)^j := by
  apply mul_right_cancel₀ (pow_ne_zero j hw0)
  rw [← pow_add,hij,hw,← mul_pow,inv_mul_cancel₀ hw0,one_pow]

theorem tail_weight (x w : K) (r i j : ℕ) (hx : x≠0) (hw : w=x^r)
    (hperiod : w^(r+2)=1) (hi : i<2*r+1) (hij : i+j=r+2) :
    siteWeight x r i = (w⁻¹)^3 * x^j / x^(r+2) := by
  have hw0 : w≠0 := by rw [hw]; exact pow_ne_zero r hx
  have hall : x^(r*(2*r+1)) = (w⁻¹)^3 := by
    rw [pow_mul,← hw]
    apply mul_right_cancel₀ (pow_ne_zero 3 hw0)
    rw [← pow_add,show 2*r+1+3=(r+2)*2 by omega,pow_mul,hperiod,one_pow,
      ← mul_pow,inv_mul_cancel₀ hw0,one_pow]
  apply (eq_div_iff (pow_ne_zero (r+2) hx)).mpr
  rw [← hij,pow_add,← mul_assoc,siteWeight_mul x r i hi,hall]

theorem weighted_sum_eq (x w : K) (r : ℕ) (hr : 2≤r) (hx : x≠0) (hw : w=x^r)
    (ho : orderOf w=r+2) (hc : (r:K)+1=0) :
    (∑ i ∈ Finset.range (2*r+1), siteWeight x r i *
      homogeneous [w^(r-1),w^r,w^(r+1),w^i] r) =
      threeWeights (w⁻¹) x / x^(r+2) := by
  have hp : w^(r+2) = 1 := ho ▸ pow_orderOf_eq_one w
  have hw0 : w≠0 := by rw [hw]; exact pow_ne_zero r hx
  rw [three_term_sum w (siteWeight x r) r hr ho hc]
  dsimp only
  rw [tail_weight x w r (r-1) 3 hx hw hp (by omega) (by omega),
    tail_weight x w r r 2 hx hw hp (by omega) (by omega),
    tail_weight x w r (r+1) 1 hx hw hp (by omega) (by omega)]
  rw [inverse_tail w (i := r-1) (j := 3) hp hw0 (by omega),
    inverse_tail w (i := r) (j := 2) hp hw0 (by omega),
    inverse_tail w (i := r+1) (j := 1) hp hw0 (by omega)]
  simp only [pow_one]
  let v := w⁻¹
  change (v^3*x^3/x^(r+2))*(1/((v^3-v^2)*(v^3-v))) +
    (v^3*x^2/x^(r+2))*(1/((v^2-v^3)*(v^2-v))) +
    (v^3*x/x^(r+2))*(1/((v-v^3)*(v-v^2))) = threeWeights v x / x^(r+2)
  unfold threeWeights
  rw [mul_comm (v^3-v^2) (v^3-v), mul_comm (v^2-v^3) (v^2-v),
    mul_comm (v-v^3) (v-v^2)]
  ring

end W91.BoseThreeWeights
