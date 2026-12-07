import TrilinearGridInterpolation

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

private def zeroChartPolynomial {K:Type*} [CommRing K] : (n:ℕ)→AxisPolynomial K n
  | 0=>0
  | n+1=>(zeroChartPolynomial n,zeroChartPolynomial n)

private theorem zeroChartPolynomial_eval {K:Type*} [CommRing K] (n:ℕ) (w:Fin n→K) :
    axisPolynomialValue n (zeroChartPolynomial n) w=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeroChartPolynomial,axisPolynomialValue,ih,mul_zero,add_zero]

private def appendChartLinear {K:Type*} [CommRing K] (a b:K) (n:ℕ)
    (P:AxisPolynomial K n) : AxisPolynomial K (n+1) :=
  (axisCombine a 0 n P P,axisCombine b 0 n P P)

private theorem appendChartLinear_eval {K:Type*} [CommRing K] (a b x:K) (n:ℕ)
    (P:AxisPolynomial K n) (w:Fin n→K) : axisPolynomialValue (n+1) (appendChartLinear a b n P)
        (Fin.cons x w)=(a*x+b)*axisPolynomialValue n P w := by
  simp only [appendChartLinear,axisPolynomialValue,Fin.cons_zero,Fin.tail_cons,axisCombine_eval]
  ring

theorem sum_axis_polynomials {K I:Type*} [CommRing K] (n:ℕ) (s:Finset I)
    (P:I→AxisPolynomial K n) : ∃ Q:AxisPolynomial K n,
      ∀ w:Fin n→K,axisPolynomialValue n Q w=∑ i∈s,axisPolynomialValue n (P i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zeroChartPolynomial n,fun w=>by simp [zeroChartPolynomial_eval]⟩
  | @insert i s hi ih =>
    obtain ⟨Q,eq⟩:=ih
    refine ⟨axisCombine 1 1 n (P i) Q,?_⟩
    intro w
    simp [axisCombine_eval,eq,Finset.sum_insert hi]

/-- A tensor of arbitrarily many shared Freiman chart coordinates becomes a
single scalar trilinear polynomial when all charts straighten on a common step. -/
theorem interpolate_chart_tensor {K I J:Type*} [CommRing K] [Fintype I] [Fintype J]
    (ux vx:I→K) (uy vy:J→K) (uz vz:I→J→K) :
    ∃ Q:AxisPolynomial K 3, ∀ x y z:K,
      axisPolynomialValue 3 Q (Fin.cons x (Fin.cons y (oneTuple z)))=
        ∑ i, ∑ j,(ux i*x+vx i)*(uy j*y+vy j)*(uz i j*z+vz i j) := by
  classical
  let term (i:I) (j:J) := appendChartLinear (ux i) (vx i) 2
    (appendChartLinear (uy j) (vy j) 1 ((uz i j,vz i j):AxisPolynomial K 1))
  choose Q row using (fun i:I=>sum_axis_polynomials 3 (univ:Finset J) (term i))
  obtain ⟨P,full⟩:=sum_axis_polynomials 3 (univ:Finset I) Q
  refine ⟨P,?_⟩
  intro x y z
  rw [full]
  apply Finset.sum_congr rfl
  intro i _
  rw [row]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term,appendChartLinear_eval,oneTuple,axisPolynomialValue,Fin.cons_zero,Fin.tail_cons]
  ring

/-- Row-dependent evaluation functionals cancel out through fixed anchors.
The coefficient functions U and V depend only on the respective coordinate,
whereas the scalar anchor values may vary freely with z. -/
theorem anchored_chart_tensor_identity {K X Y Z I J:Type*} [CommRing K] [Fintype I] [Fintype J]
    (F:X→Y→Z→K) (a:I→X) (b:J→Y) (U:I→X→K) (V:J→Y→K)
    (x:X) (y:Y) (z:Z)
    (row:F x y z=∑ i,U i x*F (a i) y z)
    (col:∀ i,F (a i) y z=∑ j,V j y*F (a i) (b j) z) :
    F x y z=∑ i,∑ j,U i x*V j y*F (a i) (b j) z := by
  rw [row]
  apply Finset.sum_congr rfl
  intro i _
  rw [col,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=> (mul_assoc _ _ _).symm)

end E138Regularity.Higher