module
prelude
public import Init.Grind
public import Init.RCases

@[expose] public section
namespace Erdos41.BosePencilRigidity
open Lean.Grind
variable {K : Type} [Field K]

/-- Closure of the coefficient subfield operations used in the proof and
independence of 1, θ, θ² over those coefficients. -/
structure Chart (K : Type) [Field K] where
  theta : K
  scalar : K → Prop
  zero : scalar 0
  one : scalar 1
  add : ∀{x y},scalar x → scalar y → scalar (x+y)
  mul : ∀{x y},scalar x → scalar y → scalar (x*y)
  sub : ∀{x y},scalar x → scalar y → scalar (x-y)
  independent : ∀{a b c},scalar a → scalar b → scalar c →
    a*theta*theta+b*theta+c=0 → a=0 ∧ b=0 ∧ c=0

/-- Two different nontrivial double-to-double rows cannot have the same
ratio over an odd-characteristic cubic chart. The hypothesis is the
cleared equality of their two squared ratios. -/
theorem odd_doubles (C : Chart K) (odd : (1:K)+1≠0) {a b c d : K}
    (ha : C.scalar a) (hb : C.scalar b) (hc : C.scalar c) (hd : C.scalar d)
    (nongap : b≠a)
    (same : ((C.theta+b)*(C.theta+c))*((C.theta+b)*(C.theta+c))=
      ((C.theta+d)*(C.theta+a))*((C.theta+d)*(C.theta+a))) :
    b=d ∧ c=a := by
  let p := (C.theta+b)*(C.theta+c)
  let q := (C.theta+d)*(C.theta+a)
  change p*p=q*q at same
  have van : (p-q)*(p+q)=0 := by grind only
  rcases Field.of_mul_eq_zero van with plus|minus
  · have pair : p=q := by grind only
    unfold p q at pair
    have cert := C.independent C.zero (C.sub (C.add hb hc) (C.add hd ha))
      (C.sub (C.mul hb hc) (C.mul hd ha))
      (show 0*C.theta*C.theta+((b+c)-(d+a))*C.theta+(b*c-d*a)=0 by grind only)
    have lin := cert.2.1
    have prod := cert.2.2
    have z : (b-d)*(b-a)=0 := by
      have e := congrArg (fun x : K => b*x) lin
      grind only
    have bd : b=d := by
      rcases Field.of_mul_eq_zero z with x|x
      · grind only
      · exact False.elim (nongap (by grind only))
    exact ⟨bd,by grind only⟩
  · unfold p q at minus
    have impossible := C.independent (C.add C.one C.one)
      (C.add (C.add hb hc) (C.add hd ha)) (C.add (C.mul hb hc) (C.mul hd ha))
      (show (1+1)*C.theta*C.theta+((b+c)+(d+a))*C.theta+(b*c+d*a)=0 by grind only)
    exact False.elim (odd impossible.1)

/-- The coincident-pole binary trace coefficients cannot agree. The
result uses only field algebra once the pencil comparison is supplied. -/
theorem distinct_trace_slopes (C : Chart K) {a b k u rho : K}
    (ha : C.scalar a) (hb : C.scalar b) (hk : C.scalar k) (hu : C.scalar u)
    (neq : b≠a) (ratio : rho*(C.theta+a)=C.theta+b) :
    rho*rho*((C.theta+a)+k)≠u*((C.theta+b)+u*k) := by
  intro coefficient
  have r := congrArg (fun x : K => rho*x) ratio
  have split : (rho-u)*((C.theta+b)+k*(rho+u))=0 := by grind only
  rcases Field.of_mul_eq_zero split with first|second
  · have ru : rho=u := by grind only
    rw [ru] at ratio
    have cert := C.independent C.zero (C.sub hu C.one) (C.sub (C.mul hu ha) hb)
      (show 0*C.theta*C.theta+(u-1)*C.theta+(u*a-b)=0 by grind only)
    have a1 := cert.2.1
    have a2 := cert.2.2
    have uu : u=1 := by grind only
    exact neq (by rw [uu] at a2; grind only)
  · have tilted := congrArg (fun x : K => x*(C.theta+a)) second
    have r2 := congrArg (fun x : K => k*x) ratio
    have cert := C.independent C.one (C.add (C.add (C.add ha hb) hk) (C.mul hk hu))
      (C.add (C.add (C.mul ha hb) (C.mul hk hb)) (C.mul (C.mul hk hu) ha))
      (show 1*C.theta*C.theta+(((a+b)+k)+k*u)*C.theta+
        ((a*b+k*b)+(k*u)*a)=0 by grind only)
    exact Field.one_ne_zero cert.1

end Erdos41.BosePencilRigidity
#print axioms Erdos41.BosePencilRigidity.odd_doubles
#print axioms Erdos41.BosePencilRigidity.distinct_trace_slopes
