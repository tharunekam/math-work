module
prelude
public import BoseDegreeBase
public import Init

@[expose] public section
namespace Erdos41.BoseDegreeThree
open Lean.Grind
universe u
variable {K : Type u} [Field K]

theorem factor5 (t u : K) :
    (t-1)*(t^4-(u-1)*(t^3+t^2+t+1))=(t^5-1)-u*(t^4-1) := by grind

theorem residual4 (t s w a b c : K) (es : s=a+w) :
    (s*c-w)+(s*b-c-w)*t+(s*a-b-w)*t^2 =
    (t^4-w*(t^3+t^2+t+1))-(t-s)*(t^3+a*t^2+b*t+c) := by
  subst s
  grind

theorem subeq {a b : K} (h : a-b=0) : a=b := by grind
theorem isolate {x b w : K} (h : x-b-w=0) : b=x-w := by grind
theorem selfsub (a : K) : a-a=0 := by grind
theorem subzero (a : K) : a-0=a := by grind
theorem undo (a w : K) : a=(a+w)-w := by grind

theorem coeffB (s w : K) : s*(s-w)-w=s^2-(s+1)*w := by grind
theorem coeffC (s w : K) : s*(s^2-(s+1)*w)-w=s^3-(s^2+s+1)*w := by grind
theorem residualS (s w : K) :
    s*(s^3-(s^2+s+1)*w)-w=s^4-w*den s := by unfold den; grind
theorem denA (s w : K) :
    den s*(s-w)-(s+s^2+s^3)=s^4-w*den s := by unfold den; grind
theorem denB (s w : K) :
    den s*(s^2-(s+1)*w)-(s^2+s^3)=(s+1)*(s^4-w*den s) := by unfold den; grind
theorem denC (s w : K) :
    den s*(s^3-(s^2+s+1)*w)-s^3=(s^2+s+1)*(s^4-w*den s) := by unfold den; grind

theorem power_one (K : Type u) [Field K] : (1:K)^4=1 := by grind

end Erdos41.BoseDegreeThree
#print axioms Erdos41.BoseDegreeThree.residual4
#print axioms Erdos41.BoseDegreeThree.denC
