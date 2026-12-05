import Chords
import PrimitiveChords
namespace SixInputs.PrimitiveChords
open IntegralChords Vieta

theorem complete_chord_classification (a b c u v w m n d : Int)
    (ha : 0<a) (hab : a≤b) (hbc : b≤c) (pr : Primitive a b c)
    (huv : u≠v) (hvw : v≠w) (huw : u≠w) (hd : d≠0)
    (hu : d^2*((1+a*u)*(1+b*u)*(1+c*u))=(m*u+n)^2)
    (hv : d^2*((1+a*v)*(1+b*v)*(1+c*v))=(m*v+n)^2)
    (hw : d^2*((1+a*w)*(1+b*w)*(1+c*w))=(m*w+n)^2) :
    ∃ k : Int, Generated k a b c ∧
      ((∃ s t : Int,a=s^2 ∧ b=t^2) ∨ (∃ s t : Int,a=s^2 ∧ c=t^2) ∨
       (∃ s t : Int,b=s^2 ∧ c=t^2)) := by
  let A:=a*b*c
  let B:=a*b+a*c+b*c
  let C:=a+b+c
  let S:=u+v+w
  let T:=u*v+u*w+v*w
  let P:=u*v*w
  have cubic (x:Int) : A*x^3+B*x^2+C*x+1=(1+a*x)*(1+b*x)*(1+c*x) := by
    dsimp [A,B,C];grind only
  obtain ⟨hs,ht,hp⟩ := chord_equations A B C u v w m n d huv hvw huw
    (by rw [cubic];exact hu) (by rw [cubic];exact hv) (by rw [cubic];exact hw)
  have eqn := integral_vieta A B C S T P (secant_constraint A B C S T P m n d hd hs ht hp)
  let k:=4*S+2*C*T+4*B*P+A*(4*S*P-T^2)
  have inv : Invariant a b c k := by
    change C^2-4*B=k*a*b*c
    calc C^2-4*B=A*k := eqn
         _ = _ := by dsimp only [A];grind only
  exact ⟨k,primitive_orbit ha hab hbc inv pr⟩

theorem tangent_identity (a b c x : Int) (h : Invariant a b c (4*x)) :
    4*((1+a*x)*(1+b*x)*(1+c*x))=(2+(a+b+c)*x)^2 := by
  unfold Invariant at h
  have h' := congrArg (fun v : Int => v*x^2) h
  grind only

theorem first_resultant (t x : Int) :
    x*(1+(t-1)^2*x)-(1+t*x)*(x*t-2*x-1)=x^2+3*x+1 := by grind only

theorem first_regular (x : Int) : (1+x)*(1+(x+3)*x)*(1+(x+2)^2*x) =
    ((1+x)*(1+(x+3)*x))^2 := by grind only

theorem first_double (x : Int) : (1+x)*(1+(4*x+4)*x)*(1+(4*x+3)^2*x) =
    (1+7*x+14*x^2+8*x^3)^2 := by grind only

#print axioms complete_chord_classification
#print axioms tangent_identity
#print axioms first_regular
#print axioms first_double
end SixInputs.PrimitiveChords
