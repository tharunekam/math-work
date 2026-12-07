import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos77PaleyRadical

/-- The first row of the pentagon circulant is (a,b,c,c,b). -/
def a (p q : ℝ) := p^2-2*p*q
def b (p q : ℝ) := 2*p*q
def c (q : ℝ) := -2*q^2
def norm (p q : ℝ) := (a p q)^2+2*(b p q)^2+2*(c q)^2
def height (p q : ℝ) := a p q+2*b p q+2*c q

theorem nonedge (p q : ℝ) : 2*a p q*c q+2*b p q*c q+(b p q)^2=0 := by
  unfold a b c
  ring

/-- Exact nonnegative gap in the unnormalized handle ratio. This is the explicit
pentagon circulant version of the 1979 Lovász upper bound. -/
theorem gram_gap (p q : ℝ) : 5*norm p q-Real.sqrt 5*(height p q)^2 =
    (5-Real.sqrt 5)*(p^2-(3+Real.sqrt 5)*p*q+(1-Real.sqrt 5)*q^2)^2 := by
  let s := Real.sqrt 5
  change 5*norm p q-s*(height p q)^2=(5-s)*(p^2-(3+s)*p*q+(1-s)*q^2)^2
  have id : 5*norm p q-s*(height p q)^2 - (5-s)*(p^2-(3+s)*p*q+(1-s)*q^2)^2 =
      (s^2-5)*(-q*(p+q)*(2*p^2-p*q*s-p*q-q^2*s+7*q^2)) := by
    unfold norm height a b c
    ring
  have sq : s^2=5 := Real.sq_sqrt (by norm_num)
  rw [sq,sub_self,zero_mul] at id
  exact sub_eq_zero.mp id

noncomputable def optimizer : ℝ := (3+Real.sqrt 5+Real.sqrt (10+10*Real.sqrt 5))/2

theorem optimizer_eq : optimizer^2-(3+Real.sqrt 5)*optimizer+(1-Real.sqrt 5)=0 := by
  have hs := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
  have hd := Real.sq_sqrt (by positivity : 0≤10+10*Real.sqrt 5)
  unfold optimizer
  nlinarith

theorem exact_ratio : 0<height optimizer 1 ∧ 0<norm optimizer 1 ∧
    5*norm optimizer 1=Real.sqrt 5*(height optimizer 1)^2 := by
  have hs : 2 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(5:ℝ)),Real.sqrt_nonneg (5:ℝ)]
  have hp : 2 < optimizer := by
    unfold optimizer
    linarith [Real.sqrt_nonneg (10+10*Real.sqrt 5)]
  have hpos : 0<height optimizer 1 := by
    unfold height a b c
    nlinarith [sq_nonneg (optimizer-2)]
  have nd : 0<norm optimizer 1 := by
    unfold norm c
    nlinarith [sq_nonneg (a optimizer 1),sq_nonneg (b optimizer 1)]
  refine ⟨hpos,nd,?_⟩
  have h := gram_gap optimizer 1
  simp only [mul_one,one_pow,optimizer_eq,zero_pow (by decide : 2≠0),mul_zero] at h
  exact sub_eq_zero.mp h

end Erdos77PaleyRadical
#print axioms Erdos77PaleyRadical.nonedge
#print axioms Erdos77PaleyRadical.gram_gap
#print axioms Erdos77PaleyRadical.optimizer_eq
#print axioms Erdos77PaleyRadical.exact_ratio
