import QueueBinomialTranslation

noncomputable section

namespace WastlundQueueTrueCenter

open WastlundQueueBinomialTranslation

/-- Translation of an arbitrary death row to a center chosen from its
actual first moment. The price and previous-row scale are independent. -/
theorem translated (d : ℕ) (r g e h : ℂ) (q old : Seq)
    (flow : ∀ j ≤ d+1, q j+g*((j:ℂ)*q j)-e*lower q j = old j-h*((j:ℂ)*old j)) :
    (1+((d:ℂ)+1)*g)*tr (-r) (d+1) q+
      ((d:ℂ)+1)*(g*r-e)*tr (-r) d q =
    (1-((d:ℂ)+1)*h)*tr (-r) (d+1) old-
      ((d:ℂ)+1)*h*r*tr (-r) d old := by
  let n (f : Seq) : Seq := fun j => (j:ℂ)*f j
  have he := locality (-r) (d+1)
    (fun j => 1*q j+1*(g*n q j+(-e)*lower q j))
    (fun j => 1*old j+(-h)*n old j)
    (by intro j hj; simpa [n,sub_eq_add_neg,add_assoc] using flow j hj)
  rw [linear (-r) 1 1,linear (-r) g (-e),linear (-r) 1 (-h)] at he
  dsimp only [n] at he
  rw [index_succ,index_succ,lower_succ] at he
  linear_combination he

/-- Exact first-moment cancellation, including the terminal column of a row. -/
theorem mean_row (D T g e h r delta t v s w : ℂ)
    (hT : T*(1+D*g)=1)
    (hm : g*r-e=(1-h)*delta-r*h)
    (hrow : (1+D*g)*t+D*(g*r-e)*v=(1-D*h)*s-D*h*r*w) :
    t=(1-D*h)*T*s-D*T*(1-h)*delta*v+D*h*T*r*(v-w) := by
  rw [hm] at hrow
  linear_combination T*hrow-t*hT

/-- After the linear part of the old translation is expanded, the
remaining first-order shift has the small factor (d-1)/j. -/
theorem shift_cancel (D T h r delta t vold old lower rem diff : ℂ)
    (flow : t=(1-D*h)*T*(old+D*delta*lower+rem)-
      D*T*(1-h)*delta*vold+D*h*T*r*diff)
    (err : vold=lower+diff) :
    t=(1-D*h)*T*(old+rem)-D*T*(D-1)*h*delta*lower+
      (D*h*T*r-D*T*(1-h)*delta)*diff := by
  rw [err] at flow
  linear_combination flow

/-- Scalar induction budget for the explicit three-halves dimension bound. -/
theorem energy_budget (g e v : ℝ) (hg : 0 ≤ g) (h1 : g ≤ 1)
    (he : 0 ≤ e) (he1 : e ≤ 1/50) (hv : 0 ≤ v) (hvs : v^2=g) :
    (1-g)*(1-2500*e^2)+74*e^2+18*g*e+17*e*v ≤ 1 := by
  have hes : e^2 ≤ 1/2500 := by nlinarith [mul_nonneg (sub_nonneg.mpr he1) (show 0 ≤ 1/50+e by linarith)]
  have hge := mul_le_mul_of_nonneg_left he1 hg
  by_cases h : g < 1/2
  · have hab : 17*e*v ≤ g/2+145*e^2 := by nlinarith [sq_nonneg (v-17*e)]
    have hb := mul_nonneg (show 0 ≤ 1/2-g by linarith) (sq_nonneg e)
    nlinarith
  · have ve : v ≤ (3/2)*g := by
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn) (show 0 < v+(3/2)*g by linarith)
      nlinarith [mul_nonneg (show 0 ≤ g-1/2 by linarith) (show 0 ≤ g by linarith)]
    have het := mul_le_mul_of_nonneg_right ve he
    have hb := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg e)
    nlinarith

end WastlundQueueTrueCenter
