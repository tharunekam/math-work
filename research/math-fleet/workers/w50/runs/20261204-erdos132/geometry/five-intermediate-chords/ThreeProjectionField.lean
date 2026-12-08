prelude
import Init.Grind
import Init.Tactics

namespace Erdos132.ThreeProjectionField

open Lean.Grind

variable {K : Type} [Field K]

def spoke (N r a : K) : K := 1 + N*r^2 - 2*r*a

def variation (a b c : K) : K := (a-b)^2 + (a-c)^2 + (b-c)^2

inductive Reorders (a b c : K) : K → K → K → Prop where
  | abc : Reorders a b c a b c
  | acb : Reorders a b c a c b
  | bac : Reorders a b c b a c
  | bca : Reorders a b c b c a
  | cab : Reorders a b c c a b
  | cba : Reorders a b c c b a

theorem scaled_variation (N r a b c : K) :
    variation (spoke N r a) (spoke N r b) (spoke N r c) = 4*r^2*variation a b c := by
  unfold variation spoke
  grind

theorem reorder_variation {a b c x y z : K} (h : Reorders a b c x y z) :
    variation a b c = variation x y z := by
  cases h <;> unfold variation <;> grind

theorem opposite_radius {N r s a b c : K} (four : (4 : K) ≠ 0)
    (levels : variation a b c ≠ 0) (different : r ≠ s)
    (h : Reorders (spoke N r a) (spoke N r b) (spoke N r c)
      (spoke N s a) (spoke N s b) (spoke N s c)) : s = -r := by
  have e := reorder_variation h
  rw [scaled_variation, scaled_variation] at e
  have prod : ((4:K)*variation a b c)*((r-s)*(r+s)) = 0 := by grind
  have nz : (4:K)*variation a b c ≠ 0 := by
    intro h0
    cases Field.of_mul_eq_zero h0 <;> contradiction
  have z := (Field.of_mul_eq_zero prod).resolve_left nz
  have rd : r-s ≠ 0 := by intro h0; apply different; grind
  have h0 := (Field.of_mul_eq_zero z).resolve_left rd
  grind

theorem opposite_level {N r a b : K} (two : (2:K) ≠ 0) (hr : r ≠ 0)
    (h : spoke N r a = spoke N (-r) b) : b = -a := by
  unfold spoke at h
  have prod : ((2:K)*r)*(a+b) = 0 := by grind
  have nz : (2:K)*r ≠ 0 := by
    intro h0
    cases Field.of_mul_eq_zero h0 <;> contradiction
  have h0 := (Field.of_mul_eq_zero prod).resolve_left nz
  grind

theorem matched_reference {r u v x y a b : K} (pin : a^2+b^2=1)
    (outside : x^2+y^2 ≠ 1)
    (h : (r*u-x)^2+(r*v-y)^2 = (r*u-a)^2+(r*v-b)^2) :
    2*(u*(a-x)+v*(b-y)) ≠ 0 ∧
      r = (1-(x^2+y^2))/(2*(u*(a-x)+v*(b-y))) := by
  let d := 2*(u*(a-x)+v*(b-y))
  have eq : r*d = 1-(x^2+y^2) := by unfold d; grind
  have nz : d ≠ 0 := by
    intro h0
    rw [h0, Semiring.mul_zero] at eq
    apply outside
    grind
  refine ⟨nz, ?_⟩
  change r = (1-(x^2+y^2))/d
  rw [Field.div_eq_mul_inv, ← eq, Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

#print axioms scaled_variation
#print axioms reorder_variation
#print axioms opposite_radius
#print axioms opposite_level
#print axioms matched_reference
end Erdos132.ThreeProjectionField
