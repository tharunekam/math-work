module
prelude
public import FiveLogLineArithmetic
import Init.ByCases

@[expose] public section
namespace Erdos41.FiveLogLineField
open BoseFourPointIdentity BosePolynomialEvaluation BoseDegreeThree
open UniversalLogLineDecoder FiveLogLineArithmetic Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

universe u
variable {K : Type u} [Field K]
abbrev eval (t : K) (p : Poly) : K := atPoint t p

def form (t x : K) (v : Coordinates) : K :=
  eval t v.a + eval t v.b*x + eval t v.c*x^2

private theorem expanded_eval (x : K) (v : Coordinates) :
    eval x (expanded v) = form (eval x parameter) x v := by
  simp only [expanded, eval, at_add, at_mul, compose_eval, form, atPoint,
    Ring.intCast_zero, Ring.intCast_one, Semiring.mul_zero, Semiring.add_zero,
    Semiring.mul_one, AddCommMonoid.zero_add]
  grind

private theorem normalized (t : K) {a b : Poly} (h : normalize a=normalize b) :
    eval t a=eval t b := by
  simpa only [at_normalize] using congrArg (atPoint t) h

private theorem exception (t : K) (hf : eval t F=0) (hg : eval t G=0)
    (hh : eval t H=0) : eval t primePoly=0 ∧ eval t J=0 := by
  have ez := normalized t FiveLogLineArithmetic.bezout
  simp only [at_add,at_mul,at_power,hf,hg,hh,Semiring.mul_zero,
    Semiring.add_zero] at ez
  have hp : eval t primePoly=0 := Field.of_pow_eq_zero _ 3 ez.symm
  have ej := normalized t modular_gcd
  simp only [at_add,at_mul,hf,hg,hp,Semiring.zero_mul,Semiring.mul_zero,
    Semiring.add_zero] at ej
  exact ⟨hp,ej.symm⟩

private theorem correction_zero (t : K) (hp : eval t primePoly=0)
    (hj : eval t J=0) (q r : Poly) : eval t (correction q r)=0 := by
  simp only [correction, eval, at_add, at_mul, hp, hj, Semiring.zero_mul,
    Semiring.mul_zero, Semiring.add_zero]

private theorem split (x t : K) (hc : x^3+x^2+x=t)
    (hp : eval t primePoly=0) (hj : eval t J=0) :
    x=eval t root1 ∨ x=eval t root2 ∨ x=eval t root3 := by
  have hs := normalized t root_sum
  have hq := normalized t root_pairs
  have hz := normalized t root_product
  rw [correction_zero t hp hj] at hs hq hz
  simp only [eval, at_add, at_mul, at_sub, atPoint, Ring.intCast_zero,
    Ring.intCast_one, Semiring.mul_zero, Semiring.add_zero, Semiring.mul_one,
    AddCommMonoid.zero_add] at hs hq hz
  have eq : (x-eval t root1)*(x-eval t root2)*(x-eval t root3)=0 := by
    change (x-atPoint t root1)*(x-atPoint t root2)*(x-atPoint t root3)=0
    grind
  rcases Field.of_mul_eq_zero eq with e|e
  · rcases Field.of_mul_eq_zero e with e|e
    · exact Or.inl (by grind)
    · exact Or.inr (Or.inl (by grind))
  · exact Or.inr (Or.inr (by grind))

private theorem from_minor (B : Base K)
    (inverse : ∀ {d : K}, B.Mem d → d≠0 → B.Mem d⁻¹)
    {t x : K} (ht : B.Mem t) (v w : Coordinates)
    (hv : B.Mem (form t x v)) (hw : B.Mem (form t x w))
    (nz : eval t (minor v w)≠0) : B.Mem x := by
  have e : eval t (minor v w)*x =
      eval t w.c*(form t x v-eval t v.a)-eval t v.c*(form t x w-eval t w.a) := by
    simp only [minor,eval,form,at_sub,at_mul]
    grind
  have h := B.mul (inverse (base_eval B ht (minor v w)) nz)
    (B.sub (B.mul (base_eval B ht w.c) (B.sub hv (base_eval B ht v.a)))
           (B.mul (base_eval B ht v.c) (B.sub hw (base_eval B ht w.a))))
  rw [← e, ← Semiring.mul_assoc, Field.inv_mul_cancel nz, Semiring.one_mul] at h
  exact h

/-- Three geometric sums determine the subfield of any given generator. -/
theorem recover (B : Base K)
    (inverse : ∀ {d : K}, B.Mem d → d≠0 → B.Mem d⁻¹) (x : K)
    (h4 : B.Mem (eval x (geometric 4))) (h14 : B.Mem (eval x (geometric 14)))
    (h33 : B.Mem (eval x (geometric 33))) : B.Mem x := by
  let t := eval x parameter
  have ht : B.Mem t := by
    change B.Mem (atPoint x parameter)
    rw [parameter_eq]
    exact B.sub h4 B.one
  have h1 : B.Mem (form t x v1) := by
    rw [← expanded_eval]
    change B.Mem (atPoint x (expanded v1))
    rw [← at_normalize, coords1]
    exact h14
  have h2 : B.Mem (form t x v2) := by
    rw [← expanded_eval]
    change B.Mem (atPoint x (expanded v2))
    rw [← at_normalize, coords2]
    exact h33
  have h3 : B.Mem (form t x v3) := by
    rw [← expanded_eval, normalized x coords3]
    change B.Mem (atPoint x (mul (geometric 14) (geometric 14)))
    rw [at_mul]
    exact B.mul h14 h14
  have h4sq : B.Mem (form t x v4) := by
    rw [← expanded_eval, normalized x coords4]
    change B.Mem (atPoint x (mul (geometric 33) (geometric 33)))
    rw [at_mul]
    exact B.mul h33 h33
  by_cases hf : eval t F=0
  · by_cases hg : eval t G=0
    · by_cases hh : eval t H=0
      · obtain ⟨hp,hj⟩ := exception t hf hg hh
        have hc : x^3+x^2+x=t := by
          simp only [t,eval,parameter,atPoint,Ring.intCast_zero,Ring.intCast_one]
          grind
        rcases split x t hc hp hj with e|e|e
        · rw [e]; exact base_eval B ht _
        · rw [e]; exact base_eval B ht _
        · rw [e]; exact base_eval B ht _
      · exact from_minor B inverse ht v2 v4 h2 h4sq hh
    · exact from_minor B inverse ht v1 v2 h1 h2 hg
  · exact from_minor B inverse ht v1 v3 h1 h3 hf

end Erdos41.FiveLogLineField
#print axioms Erdos41.FiveLogLineField.recover
