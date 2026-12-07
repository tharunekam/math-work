module
prelude
public import Init
public import Init.Grind.Ring.Field
@[expose] public section

namespace Erdos41.QuadraticMomentFold
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
universe u
variable {K : Type u} [Field K]

theorem expand (a x : K) :
    (x+a*x^2)^2=x^2+2*a*x^3+a^2*x^4 ∧
    (x+a*x^2)^3=x^3+3*a*x^4+3*a^2*x^5+a^3*x^6 := by
  constructor <;> grind

private theorem cancel {u v : K} (hu : u≠0) (h : u*v=0) : v=0 := by
  have hi : u*u⁻¹=1 := Field.mul_inv_cancel hu
  have he := congrArg (fun z : K => z*u⁻¹) h
  grind

/-- Three folded moment differences determine all six base-field differences. -/
theorem recover (E : K → Prop) (a : K) (ha : a≠0) (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (twice : ∀ z, E z → E (2*z)) (thrice : ∀ z, E z → E (3*z))
    (indep : ∀ x y, E x → E y → x+a*y=0 → x=0 ∧ y=0)
    (s t u v w z : K) (hs : E s) (ht : E t) (hu : E u) (hv : E v) (hw : E w) (hz : E z)
    (first : s+a*t=0) (second : t+2*a*u+a^2*v=0)
    (third : u+3*a*v+3*a^2*w+a^3*z=0) :
    s=0 ∧ t=0 ∧ u=0 ∧ v=0 ∧ w=0 ∧ z=0 := by
  obtain ⟨hs0,ht0⟩ := indep s t hs ht first
  have eq2 : a*(2*u+a*v)=0 := by grind
  obtain ⟨hu2,hv0⟩ := indep (2*u) v (twice u hu) hv (cancel ha eq2)
  have hu0 := cancel h2 hu2
  have eq3 : a*(a*(3*w+a*z))=0 := by grind
  obtain ⟨hw3,hz0⟩ := indep (3*w) z (thrice w hw) hz (cancel ha (cancel ha eq3))
  exact ⟨hs0,ht0,hu0,hv0,cancel h3 hw3,hz0⟩

end Erdos41.QuadraticMomentFold
#print axioms Erdos41.QuadraticMomentFold.expand
#print axioms Erdos41.QuadraticMomentFold.recover
