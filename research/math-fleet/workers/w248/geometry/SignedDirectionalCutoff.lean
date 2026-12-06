import Init

/-! Finite comparison types for the complete signed cutoff ledger.  For a
chosen rank d, the tags of A,B,m are 0 on (-∞,d-5], 1,...,4 on the
four successive singleton positions, and 5 on [d,∞).  A radius uses
tags 5,4,3 for d,d-1,d-2.  Every individual weight actually queried is
at an interior tag in {1,2,3,4}. -/

namespace CayleyGrowth.SignedDirectionalCutoff

def weight (k m : Nat) (even : Bool) : Int :=
  if m < k then 0 else if even = true ∧ k = m then 1 else 2

def rotationDelta (r a b m : Nat) (even : Bool) : Int :=
  (if r-2 ≤ a then weight (r-2) m even else 0) +
  (if r-1 ≤ a then -(weight (r-1) m even)
   else if r-1 ≤ b then weight (r-1) m even else 0)

def translationDelta (r a b m : Nat) (flat : Bool) : Int :=
  let boundary : Int := if b=m then 1 else 2
  if b+1=r then (if b=m ∨ flat=true then boundary else 0)
  else if b+2=r ∧ a=b then boundary else 0

def rotationLoss (a b m : Nat) (even : Bool) : Int :=
  (if a=3 ∧ a<b then 2 else 0) +
  (if b=3 ∧ a=b then 1 else 0) +
  (if even=true ∧ a=b ∧ b=m ∧ m=4 then 1 else 0)

def translationLoss (a b m : Nat) (flat : Bool) : Int :=
  (if b=4 ∧ (b=m ∨ flat=true) then 1 else 0) +
  (if b=3 ∧ a=b then 1 else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem all_rotation_types : ∀ (a b m : Fin 6) (even : Bool),
    a ≤ b → b ≤ m → (even=true → a=b) →
    let x := rotationDelta 5 a.val b.val m.val even
    let y := rotationDelta 4 a.val b.val m.val even
    let z := rotationDelta 3 a.val b.val m.val even
    x-2*y ≤ 2*rotationLoss a.val b.val m.val even ∧
    x-y-z ≤ 2*rotationLoss a.val b.val m.val even := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem all_translation_types : ∀ (a b m : Fin 6) (flat : Bool),
    a ≤ b → b ≤ m →
    let x := translationDelta 5 a.val b.val m.val flat
    let y := translationDelta 4 a.val b.val m.val flat
    let z := translationDelta 3 a.val b.val m.val flat
    x-2*y ≤ 2*translationLoss a.val b.val m.val flat ∧
    x-y-z ≤ 2*translationLoss a.val b.val m.val flat := by decide

theorem signed_two_child_and_occupation (x y X Y dx dy p : Int)
    (hx : x=2*X+dx) (hy : y=2*Y+dy)
    (budget : dx-2*dy ≤ 2*(2*Y-X)) (boundary : x+y ≤ p) :
    x ≤ 2*y ∧ 3*x ≤ 2*p := by omega

theorem colex_deficit (x y z xt xs yt ys : Int)
    (now : x=xt+xs) (_prev : y=yt+ys) :
    y+z-x = (y-xt)+(yt-xs)+(z-yt) := by omega

theorem signed_fibonacci_and_two_back (x y z X Y Z dx dy dz q : Int)
    (hx : x=2*X+dx) (hy : y=2*Y+dy) (hz : z=2*Z+dz)
    (budget : dx-dy-dz ≤ 2*(Y+Z-X)) (boundary : y+z ≤ q) :
    x ≤ y+z ∧ x ≤ q := by omega

#print axioms all_rotation_types
#print axioms all_translation_types
#print axioms signed_two_child_and_occupation
#print axioms colex_deficit
#print axioms signed_fibonacci_and_two_back

end CayleyGrowth.SignedDirectionalCutoff
