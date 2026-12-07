module
prelude
public import MomentPairCoordinates

@[expose] public section
namespace Erdos41.PhysicalMomentSecantLine
open Lean.Grind
open Erdos41.MomentPairCoordinates
attribute [local instance] Ring.intCast Semiring.natCast

universe u
variable {K : Type u} [Field K]

def IsSecant (a b c : K) : Prop :=
  ∃ x y : K, a=x-y ∧ b=x^2-y^2 ∧ c=x^3-y^3

private theorem vanishes {a b c : K} (h : IsSecant a b c) :
    invariant a b c=0 := by
  obtain ⟨x,y,ha,hb,hc⟩ := h
  rw [ha,hb,hc]
  exact secant_zero x y

/-- Each nonvertical direction with nonzero first coordinate has at most
one opposite pair of nonzero secants of the cubic moment curve. -/
theorem collinear {a b c s t : K} (a0 : a≠0) (s0 : s≠0) (t0 : t≠0)
    (hs : IsSecant (s*a) (s*b) (s*c))
    (ht : IsSecant (t*a) (t*b) (t*c)) : t=s ∨ t= -s := by
  have zs := vanishes hs
  have zt := vanishes ht
  have eq : s^2*(t^2*(a^4*((t-s)*(t+s))))=0 := by
    calc
      s^2*(t^2*(a^4*((t-s)*(t+s)))) =
          t^2*invariant (s*a) (s*b) (s*c) -
          s^2*invariant (t*a) (t*b) (t*c) := by
            unfold invariant
            grind only
      _ = 0 := by rw [zs,zt]; grind only
  rcases Field.of_mul_eq_zero eq with e | e
  · exact False.elim (s0 (Field.of_pow_eq_zero s 2 e))
  rcases Field.of_mul_eq_zero e with e | e
  · exact False.elim (t0 (Field.of_pow_eq_zero t 2 e))
  rcases Field.of_mul_eq_zero e with e | e
  · exact False.elim (a0 (Field.of_pow_eq_zero a 4 e))
  rcases Field.of_mul_eq_zero e with diff | sum
  · exact Or.inl (by grind only)
  · exact Or.inr (by grind only)

/-- A secant with zero first coordinate is the zero vector. -/
theorem zero_first {a b c : K} (h : IsSecant a b c) (ha : a=0) :
    b=0 ∧ c=0 := by
  obtain ⟨x,y,hx,hy,hz⟩ := h
  have eq : x=y := by grind only
  rw [eq] at hy hz
  constructor <;> grind only

end Erdos41.PhysicalMomentSecantLine
#print axioms Erdos41.PhysicalMomentSecantLine.collinear
#print axioms Erdos41.PhysicalMomentSecantLine.zero_first
