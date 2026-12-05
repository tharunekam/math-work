import Init

namespace MathFleet.W104.MixedNine
open Lean.Grind
variable {R : Type} [CommRing R] [IsCharP R 2]

theorem fourth_power {x T n : R} (h : x^2=T*x+n) :
    x^4=T^3*x+T^2*n+n^2 := by
  have h₂ := congrArg (fun z : R => z^2) h
  have ht := congrArg (fun z : R => T^2*z) h
  grind

theorem eighth_power {x T n : R} (h : x^2=T*x+n) :
    x^8=T^7*x+T^6*n+T^4*n^2+n^4 := by
  have h₄ := fourth_power h
  have h₂ := congrArg (fun z : R => z^2) h₄
  have ht := congrArg (fun z : R => T^6*z) h
  grind

theorem ninth_power {x T n : R} (h : x^2=T*x+n) :
    x^9=(T^8+T^6*n+T^4*n^2+n^4)*x+T^7*n := by
  have h₈ := congrArg (fun z : R => x*z) (eighth_power h)
  have ht := congrArg (fun z : R => T^7*z) h
  grind

theorem ground_difference (T s n : R) :
    (T^8+T^6*n+T^4*n^2+n^4)*(n+s)^2+
      (T^8+T^6*(n+s)+T^4*(n+s)^2+(n+s)^4)*n^2 =
    s*(T^8*s+T^6*(n*(n+s))+s*(n*(n+s))^2) := by grind

theorem branch_one (s : R) :
    s*((s+1)^4*s)^2+(s+1)^6*((s+1)^4*s)+(s+1)^8*s=0 := by grind

theorem both_branches (T s u : R) (hT : T=s+1) :
    (u+T^4*s)*(s*u+T^4)=s*u^2+T^6*u+T^8*s := by rw [hT]; grind

theorem norm_construction {w s : R} (h : s*(w^2+w)=s^4+1) :
    (s*w)*(s*w+s)=(s+1)^4*s := by
  have hs := congrArg (fun z : R => s*z) h
  grind

theorem absolute_trace_relation (a w : R) :
    (a+a^2)*w+a^2*(w^2+w)=(a*w)^2+a*w := by grind

theorem ground_output_numerator (s : R) :
    (s+1)^6+s*(s^2+(s+1)^4+(s+1)^3)=s^6+s^5+1 := by grind

theorem at_most_six_equation {s y : R} (h : s*y=s^6+s^5+1) :
    s^6+s^5+y*s+1=0 := by grind

#print axioms fourth_power
#print axioms eighth_power
#print axioms ninth_power
#print axioms ground_difference
#print axioms branch_one
#print axioms both_branches
#print axioms norm_construction
#print axioms absolute_trace_relation
#print axioms ground_output_numerator
#print axioms at_most_six_equation
end MathFleet.W104.MixedNine
