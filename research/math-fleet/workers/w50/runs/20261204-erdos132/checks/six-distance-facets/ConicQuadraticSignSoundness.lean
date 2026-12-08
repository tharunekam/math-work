import ConicQuadraticPinSigns
import RealRootCoverPolynomial

namespace Erdos132.ConicFiber
open Erdos132.RealRootCover (Coeffs val)

private theorem unit_term (c u : ℝ) (lu : 0≤u) (ru : u≤1) : min 0 c≤c*u := by
  by_cases pos : 0≤c
  · rw [min_eq_left pos]
    exact mul_nonneg pos lu
  · rw [min_eq_right (le_of_not_ge pos)]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left ru (le_of_not_ge pos)

private theorem unit_quadratic (a b c D L H t : ℝ) (hd : 0<D) (width : L<H)
    (range : L≤D*t ∧ D*t≤H)
    (positive : 0<a*D^2+b*D*L+c*L^2 + min 0 ((b*D+2*c*L)*(H-L)) + min 0 (c*(H-L)^2)) :
    0<a+b*t+c*t^2 := by
  let u:=(D*t-L)/(H-L)
  have hw : 0<H-L:=sub_pos.mpr width
  have lu : 0≤u:=div_nonneg (sub_nonneg.mpr range.1) hw.le
  have ru : u≤1 := (div_le_one hw).mpr (sub_le_sub_right range.2 L)
  have eu : (H-L)*u=D*t-L := by
    dsimp [u]
    field_simp
  have up : u^2≤1 := by nlinarith only [mul_nonneg lu (sub_nonneg.mpr ru),ru]
  have e1:=unit_term ((b*D+2*c*L)*(H-L)) u lu ru
  have e2:=unit_term (c*(H-L)^2) (u^2) (sq_nonneg u) up
  have scaled : D^2*(a+b*t+c*t^2)=a*D^2+b*D*L+c*L^2+
      ((b*D+2*c*L)*(H-L))*u+c*(H-L)^2*u^2 := by
    have t1 : D*t=L+(H-L)*u:=by linarith only [eu]
    calc
      D^2*(a+b*t+c*t^2)=a*D^2+b*D*(D*t)+c*(D*t)^2 := by ring
      _ = _ := by rw [t1]; ring
  have hp : 0<D^2*(a+b*t+c*t^2) := by rw [scaled]; linarith only [positive,e1,e2]
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hd)).mp hp

private theorem val_three (p : Coeffs) (h : p.length≤3) (t : ℝ) :
    val t p=(p.getD 0 0:ℝ)+(p.getD 1 0:ℝ)*t+(p.getD 2 0:ℝ)*t^2 := by
  rcases p with _|⟨a,p⟩
  · simp [val]
  rcases p with _|⟨b,p⟩
  · simp [val]
  rcases p with _|⟨c,p⟩
  · simp [val]; ring
  rcases p with _|⟨d,p⟩
  · simp [val]; ring
  · simp at h

/-- Positive on the entire closed exceptional interval, including its two
endpoints, allowing either sign of the two nonconstant coefficients. -/
theorem positive_on_bay (E : Fiber) (p : Coeffs) (t : ℝ) (hd : 0<E.D) (width : E.lo<E.hi)
    (check : signedPositive E p=true) (range : (E.lo:ℝ)≤E.D*t ∧ E.D*t≤(E.hi:ℝ)) :
    0<val t p := by
  obtain ⟨degree,ineq⟩:=of_decide_eq_true check
  rw [val_three p degree t]
  apply unit_quadratic _ _ _ (E.D:ℝ) (E.lo:ℝ) (E.hi:ℝ) t (by exact_mod_cast hd)
    (by exact_mod_cast width) range
  unfold lowerQuadratic at ineq
  exact_mod_cast ineq

end Erdos132.ConicFiber
#print axioms Erdos132.ConicFiber.positive_on_bay
