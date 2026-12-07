module
prelude
public import Init
public import Init.Grind.Ring.Field
@[expose] public section

namespace Erdos41.FourSumHadamard
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

theorem factorization (a b c d : Int) :
    3*((a+b-c-d)*(a+c-b-d)*(a+d-b-c)) =
      8*(a^3+b^3+c^3+d^3)-6*(a+b+c+d)*(a^2+b^2+c^2+d^2)+(a+b+c+d)^3 := by
  grind

theorem recover (a b c d S u v w : Int) (total : S=a+b+c+d)
    (first : u=a+b-c-d) (second : v=a+c-b-d) (third : w=a+d-b-c) :
    4*a=S+u+v+w ∧ 4*b=S+u-v-w ∧ 4*c=S-u+v-w ∧ 4*d=S-u-v+w := by
  omega

end Erdos41.FourSumHadamard
#print axioms Erdos41.FourSumHadamard.factorization
#print axioms Erdos41.FourSumHadamard.recover
