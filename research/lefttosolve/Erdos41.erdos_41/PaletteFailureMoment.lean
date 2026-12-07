module
prelude
public import PaletteProductTest

@[expose] public section
namespace Erdos41.PaletteFailureMoment
open PaletteProductTest

/-- A coordinate records a site test and a rational upper bound num/den
on its contribution to selected intersections. -/
structure Test (α : Type) extends Axis α where
  num : Nat
  den : Nat

def denoms : List (Test α) → Nat
  | [] => 1
  | t::ts => t.den*denoms ts

def budget : List (Test α) → Nat
  | [] => 1
  | t::ts => (t.a*t.den+t.b*t.num)*budget ts

def face : List (Test α) → List α → Nat → Nat → Prop
  | [],xs,u,v => xs.length*v≤u
  | t::ts,xs,u,v => face ts xs u v ∧ face ts (xs.filter t.hit) (u*t.num) (v*t.den)

/-- All nonnegative weighted moments of the individual site tests are
bounded by independent rational factors as soon as every subset intersection
obeys its hereditary size inequality. -/
theorem moment (ts : List (Test α)) (xs : List α) (u v : Nat) (faces : face ts xs u v) :
    v*denoms ts*(xs.map (weight (ts.map Test.toAxis))).sum ≤ u*budget ts := by
  rw [←score_eq_sum]
  induction ts generalizing xs u v with
  | nil => simpa only [List.map_nil,score,budget,denoms,face,Nat.mul_one,Nat.mul_comm v xs.length] using faces
  | cons t ts ih =>
    obtain ⟨left,right⟩ := faces
    have first := Nat.mul_le_mul_left (t.a*t.den) (ih xs u v left)
    have second := Nat.mul_le_mul_left t.b (ih (xs.filter t.hit) (u*t.num) (v*t.den) right)
    have both := Nat.add_le_add first second
    simpa only [List.map_cons,score,denoms,budget,Nat.mul_add,Nat.add_mul,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using both

end Erdos41.PaletteFailureMoment
#print axioms Erdos41.PaletteFailureMoment.moment
