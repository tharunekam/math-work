import FourCoefficient
import SpectrumFields
import Mathlib.Tactic

namespace Erdos132.FourCoefficient
open Polynomial

def eval (v : V) (t : ℝ) : ℝ :=
  v.a+(v.b:ℝ)*t+(v.c:ℝ)*t^2+(v.d:ℝ)*t^3

def equation : Modulus → ℝ → ℝ
  | .linear p,t => t+p
  | .quadratic p q,t => t^2+(q:ℝ)*t+p
  | .cubic p q r,t => t^3+(r:ℝ)*t^2+(q:ℝ)*t+p
  | .quartic p q r s,t => t^4+(s:ℝ)*t^3+(r:ℝ)*t^2+(q:ℝ)*t+p

@[simp] theorem eval_add (u v : V) (t : ℝ) : eval (add u v) t=eval u t+eval v t := by
  simp [eval,add]
  ring

@[simp] theorem eval_sub (u v : V) (t : ℝ) : eval (sub u v) t=eval u t-eval v t := by
  simp [eval,sub]
  ring

@[simp] theorem eval_scale (n : ℤ) (v : V) (t : ℝ) : eval (scale n v) t=(n:ℝ)*eval v t := by
  simp [eval,scale]
  ring

theorem eval_step {m : Modulus} {t : ℝ} (hr : equation m t=0)
    (v : V) (hv : Closed m v) : eval (step m v) t=t*eval v t := by
  obtain ⟨a,b,c,d⟩ := v
  cases m with
  | linear p =>
    change b=0 ∧ c=0 ∧ d=0 at hv
    obtain ⟨rfl,rfl,rfl⟩ := hv
    simp [eval,step]
    simp only [equation] at hr
    linear_combination -(a:ℝ)*hr
  | quadratic p q =>
    change c=0 ∧ d=0 at hv
    obtain ⟨rfl,rfl⟩ := hv
    simp [eval,step]
    simp only [equation] at hr
    linear_combination -(b:ℝ)*hr
  | cubic p q r =>
    change d=0 at hv
    subst d
    simp [eval,step]
    simp only [equation] at hr
    linear_combination -(c:ℝ)*hr
  | quartic p q r s =>
    simp [eval,step]
    simp only [equation] at hr
    linear_combination -(d:ℝ)*hr

theorem eval_mul {m : Modulus} {t : ℝ} (hr : equation m t=0)
    (u v : V) (hv : Closed m v) : eval (mul m u v) t=eval u t*eval v t := by
  simp only [mul,eval_add,eval_scale,eval_step hr _ (step_closed _ _),eval_step hr _ hv]
  unfold eval
  ring

noncomputable def poly (v : V) : ℚ[X] :=
  C (v.a:ℚ)+C (v.b:ℚ)*X+C (v.c:ℚ)*X^2+C (v.d:ℚ)*X^3

theorem evaluate_poly (v : V) (t : ℝ) : aeval t (poly v)=eval v t := by
  simp [poly,eval]

theorem poly_injective : Function.Injective poly := by
  intro u v h
  have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) h
  have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) h
  have h2 := congrArg (fun f : ℚ[X] => f.coeff 2) h
  have h3 := congrArg (fun f : ℚ[X] => f.coeff 3) h
  norm_num [poly,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at h0 h1 h2 h3
  rcases u with ⟨a,b,c,d⟩
  rcases v with ⟨a',b',c',d'⟩
  have ea : a = a' := h0
  subst a'
  have ebQ : (b : ℚ) = (b' : ℚ) := add_left_cancel h1
  have eb : b = b' := by exact_mod_cast ebQ
  subst b'
  have ecQ : (c : ℚ) = (c' : ℚ) := add_left_cancel h2
  have ec : c = c' := by exact_mod_cast ecQ
  subst c'
  have edQ : (d : ℚ) = (d' : ℚ) := add_left_cancel h3
  have ed : d = d' := by exact_mod_cast edQ
  subst d'
  rfl

/-- A reduced computed zero test is valid in every real embedding of the chosen
irreducible factor. The degree hypothesis includes the ambient-degree-one case. -/
theorem nonzero_at {f : ℚ[X]} {t : ℝ} (root : aeval t f=0) (irr : Irreducible f)
    {v : V} (small : (poly v).natDegree<f.natDegree) (nz : v≠constant 0) :
    eval v t≠0 := by
  rw [← evaluate_poly]
  apply Erdos132.SpectrumFields.nonzero_value t root irr small
  intro h
  apply nz
  apply poly_injective
  simpa [constant,poly] using h

end Erdos132.FourCoefficient
#print axioms Erdos132.FourCoefficient.eval_step
#print axioms Erdos132.FourCoefficient.eval_mul
#print axioms Erdos132.FourCoefficient.nonzero_at
