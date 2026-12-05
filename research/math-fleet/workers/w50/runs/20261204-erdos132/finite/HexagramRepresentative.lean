import HexagramRigidity
import ThirteenCutCore

namespace Erdos132.HexagramRepresentative

open Erdos132.HexagramRigidity (Plane Vertex squared)
open Erdos132.ThirteenCuts (colour)

def word : ℕ := 19014463471622380551310921033539075383604677133640369356311742163980800

/-- Map the coordinate order in TriangularModels to the literal first
10,099-census word. The 24 edges of squared length one have octal label 1. -/
def index (i : Vertex) : Vertex :=
  match i.val with
  | 0 => 1
  | 1 => 7
  | 2 => 4
  | 3 => 8
  | 4 => 12
  | 5 => 11
  | 6 => 0
  | 7 => 5
  | 8 => 2
  | 9 => 9
  | 10 => 10
  | 11 => 6
  | _ => 3

theorem index_injective : Function.Injective index := by
  exact (by decide : ∀ i j : Vertex, index i=index j → i=j)

def embedding : Vertex ↪ Vertex := ⟨index,index_injective⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem unit_cases : ∀ i j : Vertex, squared i j=1 →
    (index i < index j ∧ colour word (index i) (index j)=1) ∨
    (index j < index i ∧ colour word (index j) (index i)=1) := by decide

/-- Squared lengths for the six octal labels in their database order. -/
def palette : ℕ → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 9
  | 3 => 12
  | 4 => 4
  | 5 => 7
  | _ => 0

theorem all_edge_labels : ∀ i j : Vertex, i≠j →
    palette (colour word (min (index i) (index j)) (max (index i) (index j)))=squared i j := by decide

/-- The 24 most common edges of the literal first word determine every
one of its seventy-eight Euclidean distances, at arbitrary positive scale. -/
theorem forced_lengths (f : Vertex ↪ Plane) {d : ℝ}
    (unit : ∀ a b : Vertex, a<b → colour word a b=1 → dist (f a) (f b)=d) (i j : Vertex) :
    (dist (f (index i)) (f (index j)))^2=(squared i j : ℝ)*d^2 := by
  apply Erdos132.HexagramRigidity.exact_metric (embedding.trans f)
  intro a b eq
  rcases unit_cases a b eq with ⟨lt,code⟩ | ⟨lt,code⟩
  · exact unit _ _ lt code
  · exact (dist_comm _ _).trans (unit _ _ lt code)

/-- The value of every squared distance is the square of the common
unit length times its database label's declared coefficient. -/
theorem forced_palette (f : Vertex ↪ Plane) {d : ℝ}
    (unit : ∀ a b : Vertex, a<b → colour word a b=1 → dist (f a) (f b)=d)
    (i j : Vertex) (different : i≠j) :
    (dist (f (index i)) (f (index j)))^2 =
      (palette (colour word (min (index i) (index j)) (max (index i) (index j))) : ℝ)*d^2 := by
  rw [all_edge_labels i j different]
  exact forced_lengths f unit i j

end Erdos132.HexagramRepresentative
#print axioms Erdos132.HexagramRepresentative.index_injective
#print axioms Erdos132.HexagramRepresentative.all_edge_labels
#print axioms Erdos132.HexagramRepresentative.forced_lengths
#print axioms Erdos132.HexagramRepresentative.forced_palette
