module
prelude
public import BosePowerRemainder

@[expose] public section
namespace Erdos41.BoseDegreeThree
open Lean.Grind
open BoseFourPointIdentity BosePolynomialEvaluation
attribute [local instance] Ring.intCast Semiring.natCast
universe u
variable {K : Type u} [Field K]

theorem Base.pow (B : Base K) {x : K} (hx : B.Mem x) (n : Nat) : B.Mem (x^n) := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using B.one
  | succ n ih => rw [Semiring.pow_succ]; exact B.mul ih hx

private theorem weighted_components (B : Base K) (s t A C : K) (r u : Numerator)
    (ind : Independent B t) (hs : B.Mem s) (ha : B.Mem A) (hc : B.Mem C)
    (value : A*rowValue s t u=C*rowValue s t r) :
    A*atPoint s u.a=C*atPoint s r.a ∧ A*atPoint s u.b=C*atPoint s r.b ∧
    A*atPoint s u.c=C*atPoint s r.c := by
  let d:=fun p q : Poly => A*atPoint s q-C*atPoint s p
  have hd : ∀ p q, B.Mem (d p q) :=
    fun p q => B.sub (B.mul ha (B.value hs q)) (B.mul hc (B.value hs p))
  have eq : d r.a u.a+d r.b u.b*t+d r.c u.c*t^2=0 := by
    change (A*atPoint s u.a-C*atPoint s r.a)+(A*atPoint s u.b-C*atPoint s r.b)*t+
      (A*atPoint s u.c-C*atPoint s r.c)*t^2=0
    unfold rowValue at value
    grind
  obtain ⟨e0,e1,e2⟩:=ind _ _ _ (hd _ _) (hd _ _) (hd _ _) eq
  exact ⟨subeq e0,subeq e1,subeq e2⟩

private theorem det_zero {A C x y z w : K} (hn : A≠0)
    (h0 : A*z=C*x) (h1 : A*w=C*y) : x*w-y*z=0 := by
  have e : A*(x*w-y*z)=0 := by
    calc A*(x*w-y*z) = x*(A*w)-y*(A*z) := by grind
         _ = 0 := by rw [h0,h1]; grind
  exact (Field.of_mul_eq_zero e).resolve_left hn

private theorem at_det (s : K) (a b c d : Poly) :
    atPoint s (det a b c d)=atPoint s a*atPoint s d-atPoint s b*atPoint s c := by
  simp only [det,at_sub,at_mul]

theorem vanishing_minors (B : Base K) (s t v : K) (hs : B.Mem s) (hv : B.Mem v)
    (ind : Independent B t) (dn : den s≠0)
    (cubic : den s*t^3+(s+s^2+s^3)*t^2+(s^2+s^3)*t+s^3=0)
    (line : t^23-1=v*(t^4-1)) :
    let r:=remainders 4
    let u:=remainders 23
    atPoint s (det r.a r.b u.a u.b)=0 ∧
    atPoint s (det r.a r.c u.a u.c)=0 ∧
    atPoint s (det r.b r.c u.b u.c)=0 := by
  let A:K:=(den s)^4
  let C:K:=v*(den s)^23
  have hden : B.Mem (den s) := B.add (B.add (B.add B.one hs) (B.pow hs 2)) (B.pow hs 3)
  have hA : A≠0 := fun h => dn (Field.of_pow_eq_zero (den s) 4 h)
  have val : A*rowValue s t (remainders 23) = C*rowValue s t (remainders 4) := by
    rw [remainder_value s t cubic 23,remainder_value s t cubic 4,line]
    change (den s)^4*((den s)^23*(v*(t^4-1)))=v*(den s)^23*((den s)^4*(t^4-1))
    grind
  obtain ⟨c0,c1,c2⟩:=weighted_components B s t A C _ _ ind hs (B.pow hden 4)
    (B.mul hv (B.pow hden 23)) val
  dsimp only
  simp only [at_det]
  exact ⟨det_zero hA c0 c1,det_zero hA c0 c2,det_zero hA c1 c2⟩

end Erdos41.BoseDegreeThree
#print axioms Erdos41.BoseDegreeThree.vanishing_minors
