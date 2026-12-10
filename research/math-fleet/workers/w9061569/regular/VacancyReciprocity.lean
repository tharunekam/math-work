import Mathlib

namespace Erdos552

theorem vacancy_profile_identity (p u e n0 n1 l0 l1 : ℤ)
    (hdeg : n0+n1+l0+l1=p+u-2+e)
    (hrow : -p*(n0+n1)+n1+l1=p+u-2-u*p+u*e) :
    p*(u-(n0+n1))=(u-1)*e+n0+l0 := by
  nlinarith only [hdeg,hrow]

theorem vacancy_row_max (p u e n0 n1 l0 : ℤ)
    (hp : 0 < p) (hu : 1 < u) (he : e=0 ∨ e=1)
    (hn0 : 0 ≤ n0) (hl0 : 0 ≤ l0)
    (h : p*(u-(n0+n1))=(u-1)*e+n0+l0) :
    n0+n1 ≤ u ∧ (n0+n1=u → e=0 ∧ n0=0 ∧ l0=0) := by
  have he0 : 0 ≤ e := by rcases he with he | he <;> omega
  have hpos : 0 ≤ (u-1)*e := mul_nonneg (by omega) he0
  constructor
  · by_contra hn
    have hh := mul_neg_of_pos_of_neg hp (show u-(n0+n1)<0 by omega)
    nlinarith only [hh,h,hpos,hn0,hl0]
  · intro hn
    have hz : (u-1)*e+n0+l0=0 := by
      rw [hn, sub_self, mul_zero] at h
      omega
    have heq : e=0 := by
      rcases he with he | he
      · exact he
      · rw [he,mul_one] at hz
        omega
    refine ⟨heq, ?_, ?_⟩ <;> omega

theorem vacancy_normal_lower (p u e n0 n1 l0 l1 : ℤ)
    (hp : 0 ≤ p) (hu : 1 ≤ u) (he : e ≤ 1)
    (hn1 : 0 ≤ n1) (hn : n0+n1 ≤ u-1)
    (hdeg : n0+n1+l0+l1=p+u-2+e)
    (hrow : -p*(n0+n1)+n1+l1=p+u-2-u*p+u*e) :
    p-2*u+2 ≤ l0 := by
  have h₁ := mul_le_mul_of_nonneg_left hn hp
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ u-1 by omega)
  nlinarith only [h₁,h₂,hn1,hn,hdeg,hrow]

theorem vacancy_zero_row (p u n0 n1 l0 l1 : ℤ)
    (hu : 1 ≤ u) (hp : u-1 < p) (hn0 : 0 ≤ n0) (hl0 : 0 ≤ l0)
    (hdeg : n0+n1+l0+l1=2*p+u-3)
    (hrow : -p*(n0+n1)+n1+l1=p-2) :
    n0+n1 ≤ 1 := by
  by_contra hn
  have h₁ := mul_le_mul_of_nonneg_left (show 2 ≤ n0+n1 by omega)
    (show 0 ≤ p by omega)
  nlinarith only [h₁,hp,hn0,hl0,hdeg,hrow]

theorem vacancy_reciprocity_budget (u L q A B E : ℤ)
    (hu : 1 ≤ u) (hL : 0 ≤ L) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hT : 2*q ≤ A+B+E) (hA : u*A ≤ (u-1)*B+E)
    (hcross : L*B ≤ (u-1)*q+E) :
    (L-u+1)*q ≤ (L+1)*E := by
  have ha : A ≤ B+E := by
    by_contra hh
    have h₁ := mul_le_mul_of_nonneg_left (show B+E+1 ≤ A by omega)
      (show 0 ≤ u by omega)
    have h₂ := mul_nonneg (show 0 ≤ u-1 by omega) hE
    nlinarith only [h₁,h₂,hA,hB,hu]
  have hb : q ≤ B+E := by omega
  have h₃ := mul_le_mul_of_nonneg_left hb hL
  nlinarith only [h₃,hcross]

theorem vacancy_family_gap (u : ℤ) (hu : 5 ≤ u) :
    u-1 < (u-1)*(u-3) := by
  have h := mul_pos (show 0 < u-1 by omega) (show 0 < u-4 by omega)
  nlinarith only [h]

theorem vacancy_old_polynomial (u w : ℤ) :
    let t := 2*u*(u-1)
    let s := t*t-2*u*u*u+4*u*u-u
    2*(t*(t+1)+t*w*w+(2*(s-1)-2*t*t-3*t)*w)-
      (t-2*w)*(t-2*w+2) =
      2*(w-u)*((t-2)*w-2*u*(u-1)*(u-1)) := by
  dsimp
  ring

theorem vacancy_integral_root_gap (u w a b : ℤ)
    (ha : 0 ≤ a) (hl : a*(u-1) ≤ b) (hr : b ≤ a*u) :
    0 ≤ (w-u)*(a*w-b) := by
  by_cases hw : u ≤ w
  · have h := mul_le_mul_of_nonneg_left hw ha
    exact mul_nonneg (by omega) (by omega)
  · have h := mul_le_mul_of_nonneg_left (show w ≤ u-1 by omega) ha
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem vacancy_extra_ledger (p t u I Q q R ell m a Delta e w E C D M V V0 Tdef extra : ℤ)
    (hp : 1 ≤ p)
    (hweighted : (t-(1+I)*u-Q)*q+2*u*R+(3*u-I-1)*ell+u*(m-a)+Tdef ≤ E-C)
    (hdefect : 2*p*Tdef=(2*p-1)*Delta-p*(p-1)*V+extra)
    (hsplit : 2*e+Delta+2*u*(R+ell)=Q*q+w)
    (hv : V=(1+I)*q+V0-ell) (hinternal : e ≤ D*(M+1)+ell) :
    (2*p*(t-(1+I)*u)-Q-p*(p-1)*(1+I))*q+2*u*R+
      (2*u*(p+1)+p*(p-1)-2*p*(I+3)+2)*ell+2*p*u*(m-a)+extra ≤
      2*p*(E-C)+2*(2*p-1)*D*(M+1)-(2*p-1)*w+p*(p-1)*V0 := by
  have hw := mul_le_mul_of_nonneg_left hweighted (show 0 ≤ 2*p by omega)
  have hs := congrArg (fun x : ℤ => (2*p-1)*x) hsplit
  have hv' := congrArg (fun x : ℤ => p*(p-1)*x) hv
  have he := mul_le_mul_of_nonneg_left hinternal (show 0 ≤ 2*(2*p-1) by omega)
  nlinarith only [hw,hdefect,hs,hv',he]

end Erdos552

#print axioms Erdos552.vacancy_profile_identity
#print axioms Erdos552.vacancy_row_max
#print axioms Erdos552.vacancy_normal_lower
#print axioms Erdos552.vacancy_zero_row
#print axioms Erdos552.vacancy_reciprocity_budget
#print axioms Erdos552.vacancy_family_gap
#print axioms Erdos552.vacancy_old_polynomial
#print axioms Erdos552.vacancy_integral_root_gap
#print axioms Erdos552.vacancy_extra_ledger
