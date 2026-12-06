import Init
import TubeWitnessCore

namespace VegaTwoValues
open VegaC00Primitive (bit tabulateSum)
open VegaCycleTubes (sparseMixed)
noncomputable section

/-- The two disjoint masks of the physical capacity classes. -/
structure Classes where
  left : Nat
  right : Nat

def count (mask : Nat) : Nat := tabulateSum 13 fun i => if bit mask i then 1 else 0

/-- The knot n/d and its literal full mask and optional pivot. Pivot 13 spells
the absence of a pivot, since physical vertices are numbered 0 through 12. -/
structure Knot where
  n : Nat
  d : Nat
  full : Nat
  pivot : Nat

def units (a : Classes) (k : Knot) : Nat := 2*k.d*count a.left*count a.right

def capacityNum (a : Classes) (k : Knot) (i : Nat) : Nat :=
  if bit a.left i then 2*(k.d-k.n)*count a.right
  else if bit a.right i then 2*k.n*count a.left else 0

def filled (a : Classes) (k : Knot) (i : Nat) : Nat :=
  if bit k.full i then capacityNum a k i else 0

def halfNum (a : Classes) (k : Knot) (i : Nat) : Nat :=
  if i=k.pivot then units a k/2-tabulateSum 13 (filled a k) else filled a k i

def Fits (a : Classes) (k : Knot) : Prop :=
  2*tabulateSum 13 (halfNum a k)=units a k ∧
  ∀ i : Fin 13, halfNum a k i.val ≤ capacityNum a k i.val

def Weak (a : Classes) (l r : Knot) : Prop :=
  25*sparseMixed (halfNum a l) (halfNum a r) ≤ units a l*units a r

def Strong (a : Classes) (l r : Knot) : Prop :=
  176*sparseMixed (halfNum a l) (halfNum a r) ≤ 7*(units a l*units a r)

/-- Exactly the physical endpoint/mixed conditions used in the real proof. -/
def Checked (a : Classes) (l r : Knot) : Prop :=
  0 < count a.left ∧ 0 < count a.right ∧ 0 < l.d ∧ 0 < r.d ∧ l.n ≤ l.d ∧ r.n ≤ r.d ∧
  l.n*r.d < r.n*l.d ∧ Fits a l ∧ Fits a r ∧
  Weak a l l ∧ Weak a l r ∧ Weak a r r ∧
  (l.n=0 ∨ Strong a l l) ∧ (r.n=r.d ∨ Strong a r r) ∧
  (Strong a l l ∨ Strong a l r ∨ Strong a r r)

instance (a : Classes) (l r : Knot) : Decidable (Checked a l r) := by
  unfold Checked Fits Weak Strong
  infer_instance

/-- Two incident intervals may use different selectors at the shared knot. -/
inductive Chain (a : Classes) : Nat → Nat → Nat → Nat → Prop where
  | segment (l r : Knot) (checked : Checked a l r) : Chain a l.n l.d r.n r.d
  | glue {ln ld mn md rn rd : Nat}
      (first : Chain a ln ld mn md) (last : Chain a mn md rn rd) : Chain a ln ld rn rd

end
end VegaTwoValues
