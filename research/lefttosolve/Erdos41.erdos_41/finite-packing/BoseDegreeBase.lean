module
prelude
public import Init.Grind.Ring.Field

@[expose] public section
namespace Erdos41.BoseDegreeThree
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

universe u
variable {K : Type u} [Field K]

structure Base (K : Type u) [Field K] where
  Mem : K → Prop
  integer : ∀ n : Int, Mem (n : K)
  add : ∀ {x y}, Mem x → Mem y → Mem (x+y)
  mul : ∀ {x y}, Mem x → Mem y → Mem (x*y)
  neg : ∀ {x}, Mem x → Mem (-x)

theorem Base.zero (B : Base K) : B.Mem 0 := by
  simpa only [Ring.intCast_zero] using B.integer 0

theorem Base.one (B : Base K) : B.Mem 1 := by
  simpa only [Ring.intCast_one] using B.integer 1

theorem Base.sub (B : Base K) {x y : K} (hx : B.Mem x) (hy : B.Mem y) : B.Mem (x-y) := by
  rw [Ring.sub_eq_add_neg]
  exact B.add hx (B.neg hy)

def Independent (B : Base K) (t : K) : Prop :=
  ∀ a b c : K, B.Mem a → B.Mem b → B.Mem c →
    a+b*t+c*t^2=0 → a=0 ∧ b=0 ∧ c=0

theorem Independent.nonzero {B : Base K} {t : K} (h : Independent B t) : t≠0 := by
  intro z
  have eq : (0 : K)+1*t+0*t^2=0 := by
    simp only [z,Semiring.one_mul,Semiring.zero_mul,Semiring.add_zero]
  exact Field.zero_ne_one (h 0 1 0 B.zero B.one B.zero eq).2.1.symm

def den (s : K) := 1+s+s^2+s^3

end Erdos41.BoseDegreeThree
#print axioms Erdos41.BoseDegreeThree.Independent.nonzero
