module
prelude
public import FourCoefficient

@[expose] public section
namespace Erdos132.FourCoefficient.Scalar
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type u} [Field R]
set_option Elab.async false

def eval (v : V) (t : R) : R :=
  (v.a : R)+(v.b : R)*t+(v.c : R)*t^2+(v.d : R)*t^3

def equation : Modulus → R → R
  | .linear p,t => t+(p:R)
  | .quadratic p q,t => t^2+(q:R)*t+(p:R)
  | .cubic p q r,t => t^3+(r:R)*t^2+(q:R)*t+(p:R)
  | .quartic p q r s,t => t^4+(s:R)*t^3+(r:R)*t^2+(q:R)*t+(p:R)

theorem eval_constant (n : Int) (t : R) : eval (constant n) t = (n : R) := by
  simp only [eval,constant,Ring.intCast_zero]
  grind only

theorem eval_add (u v : V) (t : R) : eval (add u v) t=eval u t+eval v t := by
  simp only [eval,add,Ring.intCast_add]
  grind only

theorem eval_sub (u v : V) (t : R) : eval (sub u v) t=eval u t-eval v t := by
  simp only [eval,sub,Ring.intCast_sub]
  grind only

theorem eval_scale (n : Int) (v : V) (t : R) : eval (scale n v) t=(n:R)*eval v t := by
  simp only [eval,scale,Ring.intCast_mul]
  grind only

/-- Polynomial reduction at a root preserves its scalar value. -/
theorem eval_step {m : Modulus} {t : R} (root : equation m t = 0)
    (v : V) (closed : Closed m v) : eval (step m v) t = t*eval v t := by
  obtain ⟨a,b,c,d⟩ := v
  cases m with
  | linear p =>
    obtain ⟨rfl,rfl,rfl⟩ : b=0 ∧ c=0 ∧ d=0 := closed
    unfold equation at root
    simp only [eval,step,Ring.intCast_zero,Ring.intCast_neg,Ring.intCast_mul]
    grind only
  | quadratic p q =>
    obtain ⟨rfl,rfl⟩ : c=0 ∧ d=0 := closed
    unfold equation at root
    simp only [eval,step,Ring.intCast_zero,Ring.intCast_neg,Ring.intCast_mul,Ring.intCast_sub]
    grind only
  | cubic p q r =>
    have equal : d=0 := closed
    subst d
    unfold equation at root
    simp only [eval,step,Ring.intCast_zero,Ring.intCast_neg,Ring.intCast_mul,Ring.intCast_sub]
    grind only
  | quartic p q r s =>
    unfold equation at root
    simp only [eval,step,Ring.intCast_neg,Ring.intCast_mul,Ring.intCast_sub]
    grind only

theorem eval_mul {m : Modulus} {t : R} (root : equation m t=0)
    (u v : V) (closed : Closed m v) : eval (mul m u v) t=eval u t*eval v t := by
  simp only [mul,eval_add,eval_scale,eval_step root _ (step_closed _ _),eval_step root _ closed]
  unfold eval
  grind only

end Erdos132.FourCoefficient.Scalar
#print axioms Erdos132.FourCoefficient.Scalar.eval_step
#print axioms Erdos132.FourCoefficient.Scalar.eval_mul
