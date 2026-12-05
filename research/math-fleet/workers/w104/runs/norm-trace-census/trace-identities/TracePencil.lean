import Init

namespace MathFleet.W104.TracePencil
open Lean.Grind
variable {R : Type} [CommRing R] [IsCharP R 2]

def tracePower (z : R) : Nat → R
  | 0 => 0
  | 1 => 1
  | k+2 => tracePower z (k+1) + z * tracePower z k

theorem root_step (x z : R) (h : x^2+x=z) (k : Nat) :
    x^(k+2) = x^(k+1) + z*x^k := by
  have hx := congrArg (fun v : R => x^k*v) h
  rw [Semiring.pow_succ, Semiring.pow_succ]
  grind

theorem trace_power_eq (x z : R) (h : x^2+x=z) :
    (k : Nat) → tracePower z k = x^k+(x+1)^k
  | 0 => by simp only [tracePower, Semiring.pow_zero]; grind
  | 1 => by simp only [tracePower, Semiring.pow_succ, Semiring.pow_zero]; grind
  | k+2 => by
    have hc : (x+1)^2+(x+1)=z := by grind
    rw [tracePower, trace_power_eq x z h (k+1), trace_power_eq x z h k,
      root_step x z h k, root_step (x+1) z hc k]
    grind

theorem cubic_difference (a b c : R) :
    (a+1)*(b+1)*(c+1)+a*b*c = a*b+a*c+b*c+a+b+c+1 := by grind

def imagProduct (a v b w : R) := a*w+b*v+v*w

theorem cubic_imaginary (a b c u v w : R) :
    imagProduct a u b v + imagProduct a u c w + imagProduct b v c w + u+v+w =
      a*(v+w)+b*(u+w)+c*(u+v)+(u*v+u*w+v*w+u+v+w) := by
  unfold imagProduct
  grind

theorem affine_cubic_plane (a b c i j k u v w : R) :
    (a+i)*(v+w)+(b+j)*(u+w)+(c+k)*(u+v)+(u*v+u*w+v*w+u+v+w) =
    (a*(v+w)+b*(u+w)+c*(u+v)+(u*v+u*w+v*w+u+v+w))+
      (i*(v+w)+j*(u+w)+k*(u+v)) := by grind

#print axioms root_step
#print axioms trace_power_eq
#print axioms cubic_difference
#print axioms cubic_imaginary
#print axioms affine_cubic_plane
end MathFleet.W104.TracePencil
