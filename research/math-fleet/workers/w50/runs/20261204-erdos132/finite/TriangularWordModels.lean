import TriangularModels

namespace Erdos132.TriangularWordModels

open Erdos132.TriangularModels (Point distSq distances)

structure Model where
  orbit : Nat
  word : Nat
  rare : Nat
  palette : List Int
  points : List Point
  deriving DecidableEq, Repr

def point (m : Model) (i : Fin 13) : Point := m.points.getD i.val (0,0)

def digit (word : Nat) (i j : Fin 13) : Nat :=
  (word >>> (3*(i.val*(25-i.val)/2+(j.val-i.val-1)))) % 8

def rareCount (m : Model) : Nat :=
  let ds := distances m.points
  (m.palette.filter fun label => let k := ds.count label; decide (0<k ∧ k≤13)).length

/-- All 78 measured labels are checked in the database's original order.
The palette is positive and injective and the 13 listed points are distinct. -/
def Valid (m : Model) : Prop :=
  m.points.length=13 ∧ m.points.Nodup ∧ m.palette.Nodup ∧
  (∀ q∈m.palette, (0:Int)<q) ∧ rareCount m=m.rare ∧
  (∀ i j : Fin 13, i≠j → point m i ≠ point m j) ∧
  (∀ i j : Fin 13, i<j →
    m.palette[digit m.word i j]? = some (distSq (point m i) (point m j)))

instance (m : Model) : Decidable (Valid m) := by unfold Valid; infer_instance

def checked (m : Model) : Bool := decide (Valid m)

theorem of_member {xs : List Model} (certificate : xs.all checked=true)
    {m : Model} (member : m∈xs) : Valid m :=
  of_decide_eq_true (List.all_eq_true.mp certificate m member)

end Erdos132.TriangularWordModels
#print axioms Erdos132.TriangularWordModels.of_member
