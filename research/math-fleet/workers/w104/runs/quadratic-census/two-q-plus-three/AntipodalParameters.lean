prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.RCases
import Init.Grind.Lemmas

namespace MathFleet.W104.AntipodalParameters
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- The three transformed reciprocal parameters add to zero. Their common
    value of P(1/z) is certified by equality after clearing denominators.
    The variable r stands for the Frobenius image of a, and wr for that of w. -/
theorem triple_parameters {a r w wr : K}
    (parameter : (a^2+r)*wr=(a^2+a)*w) :
    (w+a*w+(a+1)*w=0) ∧
    ((wr+w)*(a*w)^2=(r*wr+a*w)*w^2) ∧
    ((wr+w)*((a+1)*w)^2=((r+1)*wr+(a+1)*w)*w^2) := by
  constructor
  · grind
  have eq1 : (wr+w)*a^2=r*wr+a*w := by grind
  have eq2 : (wr+w)*(a+1)^2=(r+1)*wr+(a+1)*w := by grind
  constructor
  · calc
      (wr+w)*(a*w)^2 = ((wr+w)*a^2)*w^2 := by grind
      _ = _ := by rw [eq1]
  · calc
      (wr+w)*((a+1)*w)^2 = ((wr+w)*(a+1)^2)*w^2 := by grind
      _ = _ := by rw [eq2]

/-- Every power moment of a common invariant cancels on one transformed triple. -/
theorem moment_cancel (w a p : K) (j : Nat) :
    p^j*w+p^j*(a*w)+p^j*((a+1)*w)=0 := by grind

/-- On the omitted binary-quadratic orbit the moment at degree one is one. -/
theorem quadratic_pair_moment {u v : K} (hu : u^2+u+1=0)
    (hv : u*v=1) : (1+u)*v+(1+v)*u=1 := by
  have ht : u+1+v=0 := by
    calc
      u+1+v = u*(u*v)+(u*v)+v := by rw [hv]; grind
      _ = (u^2+u+1)*v := by grind
      _ = 0 := by rw [hu]; grind
  grind

/-- Equal nonzero projected values and a common adjoint vector would force
    relative traces into the binary fixed field. Here s and S are B+C and
    its Frobenius image, and V is the Frobenius image of B/s. -/
theorem adjoint_fixed_point {s S v V w z : K}
    (hwS : w*S=1) (projected : w=V+v+1)
    (root : (z^2)*s=1)
    (adjoint : z+v+w*(S*V+1)=0) :
    s=1 ∧ (S=1 → V=v) := by
  have h : w*(S*V+1)=v+1 := by
    calc w*(S*V+1) = (w*S)*V+w := by grind
         _ = v+1 := by rw [hwS,projected]; grind
  rw [h] at adjoint
  have hz : z=1 := by grind
  rw [hz] at root
  constructor
  · grind
  · intro hS
    rw [hS] at hwS
    grind


omit [IsCharP K 2] in
private theorem product_nonzero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  rcases Field.of_mul_eq_zero h with h | h
  · exact ha h
  · exact hb h

omit [IsCharP K 2] in
private theorem square_nonzero {a : K} (ha : a ≠ 0) : a^2 ≠ 0 := by
  intro h
  exact product_nonzero ha ha (by grind)

omit [IsCharP K 2] in
private theorem quotient_eq {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a*d=c*b) : a/b=c/d := by
  calc a/b = (a*b⁻¹)*(d*d⁻¹) := by rw [Field.mul_inv_cancel hd,Field.div_eq_mul_inv]; grind
       _ = (a*d)*(b⁻¹*d⁻¹) := by grind
       _ = (c*b)*(b⁻¹*d⁻¹) := by rw [h]
       _ = (b*b⁻¹)*(c*d⁻¹) := by grind
       _ = c/d := by rw [Field.mul_inv_cancel hb,Field.div_eq_mul_inv]; grind

def invariant (rho : K → K) (w : K) : K := (rho w+w)/w^2

/-- The rational invariant and all its weighted moments agree and cancel on
    one projective orbit for any unital field endomorphism satisfying the
    displayed normalization equation. The reciprocal parameters are
    w, aw, and (a+1)w. -/
theorem normalized_cluster_moment (rho : K → K)
    (hadd : ∀ x y, rho (x+y)=rho x+rho y)
    (hmul : ∀ x y, rho (x*y)=rho x*rho y) (hone : rho 1=1)
    {a w : K} (ha : a ≠ 0) (ha1 : a+1 ≠ 0) (hw : w ≠ 0)
    (parameter : (a^2+rho a)*rho w=(a^2+a)*w) (j : Nat) :
    invariant rho w = invariant rho (a*w) ∧
    invariant rho w = invariant rho ((a+1)*w) ∧
    (invariant rho w)^j*w+(invariant rho (a*w))^j*(a*w)+
      (invariant rho ((a+1)*w))^j*((a+1)*w)=0 := by
  have data := triple_parameters parameter
  have e1 : invariant rho w=invariant rho (a*w) := by
    unfold invariant
    rw [hmul]
    exact quotient_eq (square_nonzero hw) (square_nonzero (product_nonzero ha hw)) data.2.1
  have e2 : invariant rho w=invariant rho ((a+1)*w) := by
    unfold invariant
    rw [hmul,hadd,hone]
    exact quotient_eq (square_nonzero hw) (square_nonzero (product_nonzero ha1 hw)) data.2.2
  refine ⟨e1,e2,?_⟩
  rw [←e1,←e2]
  exact moment_cancel w a _ j

#print axioms normalized_cluster_moment
#print axioms triple_parameters
#print axioms moment_cancel
#print axioms quadratic_pair_moment
#print axioms adjoint_fixed_point
end MathFleet.W104.AntipodalParameters
