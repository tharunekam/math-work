import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem moebius_three_edges {K : Type*} [Field K] [CharP K 2] {x y z w : K}
    (h1 : (x+1)*y=1) (h2 : (y+1)*z=1) (h3 : (z+1)*w=1) : w=x := by
  have hy : y≠0:=by intro e;rw [e,mul_zero] at h1;exact zero_ne_one h1
  have hz : z+1≠0:=by intro e;rw [e,zero_mul] at h3;exact zero_ne_one h3
  have hxy : x*y=y+1 := by
    have a:=congrArg (fun u : K=>u+y) h1
    simpa only [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,add_comm 1 y] using a
  have hzx : z*x=x+1 := by
    apply mul_right_cancel₀ hy
    rw [mul_assoc,hxy,mul_comm z (y+1),h2,h1]
  apply mul_left_cancel₀ hz
  rw [h3,add_mul,one_mul,hzx,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

end

end MathFleet.W23.A401119
