import Mathlib

/-! Two six-cube witnesses. Bits 0 through 191 index the undirected edges
by axis, then by increasing lower endpoint. Each axis has 32 slots.
The 131-edge graph deletes the sole retained side of the face through
vertex zero in axes zero and one. -/

namespace MathFleet.W58.Q6Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Vertex := Fin 64
abbrev Axis := Fin 6

def coveredMask : Nat := 0xef9669bfef6996bfef9669bf3ddedee55ee7e77cc77d7dda

def emptyMask : Nat := 0xef9669bfef6996bfef9669bf3ddedee55ee7e77cc77d7dd8

/-- Delete position i from the binary representation of the vertex.
This gives the within-axis edge index at either endpoint. -/
def edgeIndex (x i : Nat) : Nat :=
  let block := 1 <<< i
  32 * i + x % block + (x >>> (i + 1)) * block

def bitAt (mask k : Nat) : Bool := ((mask >>> k) &&& 1) == 1

def edge (mask : Nat) (x : Vertex) (i : Axis) : Bool :=
  bitAt mask (edgeIndex x.val i.val)

def flip (x : Vertex) (i : Axis) : Vertex :=
  ⟨(x.val ^^^ (1 <<< i.val)) % 64, Nat.mod_lt _ (by decide)⟩

theorem index_unoriented : ∀ (x : Vertex) (i : Axis),
    edgeIndex (flip x i).val i.val = edgeIndex x.val i.val := by
  decide +kernel

theorem edge_unoriented (mask : Nat) (x : Vertex) (i : Axis) :
    edge mask (flip x i) i = edge mask x i :=
  congrArg (bitAt mask) (index_unoriented x i)

/-- List every retained undirected edge by its unique axis-slot index. -/
def edgeList (mask : Nat) : List Nat :=
  (List.range 192).filter (bitAt mask)

/-- Count the four actual edges around a square rooted at vertex x. -/
def sides (mask x i j : Nat) : Nat :=
  [bitAt mask (edgeIndex x i),
   bitAt mask (edgeIndex (x ^^^ (1 <<< j)) i),
   bitAt mask (edgeIndex x j),
   bitAt mask (edgeIndex (x ^^^ (1 <<< i)) j)].count true

/-- All coordinate faces, with increasing axes and the base vertex zero
on both axes. Each face is represented once. -/
def faceCounts (mask : Nat) : List Nat :=
  (List.range 6).flatMap fun i =>
    (List.range 6).flatMap fun j =>
      if i < j then
        ((List.range 64).filter fun x => !(bitAt x i) && !(bitAt x j)).map
          fun x => sides mask x i j
      else []

def histogram (mask : Nat) : List Nat :=
  (List.range 5).map fun t => (faceCounts mask).count t

theorem edge_counts : (edgeList coveredMask).length = 132 ∧
    (edgeList emptyMask).length = 131 := by
  decide +kernel

/-- Every coordinate face, rooted at any of its four vertices, has at
most three retained sides in both graphs. The first graph covers them all. -/
theorem square_bounds : ∀ (x : Vertex) (i j : Axis), i ≠ j →
    1 ≤ sides coveredMask x.val i.val j.val ∧
    sides coveredMask x.val i.val j.val ≤ 3 ∧
    sides emptyMask x.val i.val j.val ≤ 3 := by
  decide +kernel

theorem prescribed_origin_face : sides emptyMask 0 0 1 = 0 ∧
    sides coveredMask 0 0 1 = 1 := by
  decide +kernel

theorem face_histograms :
    (faceCounts coveredMask).length = 240 ∧
    (faceCounts emptyMask).length = 240 ∧
    histogram coveredMask = [0, 12, 36, 192, 0] ∧
    histogram emptyMask = [1, 11, 40, 188, 0] := by
  decide +kernel

theorem single_deletion : emptyMask ^^^ coveredMask = 2 ∧
    edge coveredMask 2 0 = true ∧ edge emptyMask 2 0 = false := by
  decide +kernel

end MathFleet.W58.Q6Witness

#print axioms MathFleet.W58.Q6Witness.edge_unoriented
#print axioms MathFleet.W58.Q6Witness.edge_counts
#print axioms MathFleet.W58.Q6Witness.square_bounds
#print axioms MathFleet.W58.Q6Witness.prescribed_origin_face
#print axioms MathFleet.W58.Q6Witness.face_histograms
#print axioms MathFleet.W58.Q6Witness.single_deletion
