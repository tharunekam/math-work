import TriangularModels

namespace Erdos132.SmallSevenLengthModels
open Erdos132.TriangularModels

def rareAt (ds : List Int) (n : Nat) (value : Int) : Prop :=
  0 < ds.count value ∧ ds.count value ≤ n

instance (ds : List Int) (n : Nat) (value : Int) : Decidable (rareAt ds n value) := by
  unfold rareAt
  infer_instance

def Counts (n unitFloor : Nat) (ps : List Point) : Prop :=
  let ds := distances ps
  ps.Nodup ∧ ps.length = n ∧ unitFloor ≤ ds.count 1 ∧
  rareAt ds n 9 ∧ rareAt ds n 12 ∧ rareAt ds n 13

instance (n unitFloor : Nat) (ps : List Point) : Decidable (Counts n unitFloor ps) := by
  unfold Counts
  infer_instance

def checked (n unitFloor : Nat) (ps : List Point) : Bool := decide (Counts n unitFloor ps)

theorem carry {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (a : p x = true) (b : xs.all p = true) : (x :: xs).all p = true := by simp [a,b]

end Erdos132.SmallSevenLengthModels
