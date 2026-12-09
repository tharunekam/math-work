import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace FiveCycleRigidity

abbrev Vertex := Fin 5
abbrev Mask := Fin 1024

/-- The ten unordered off-diagonal pairs are numbered in lexicographic order.
The value on the diagonal is never used in a fitting condition. -/
def pairIndex (x y : Vertex) : Nat :=
  (#[0,0,1,2,3,0,0,4,5,6,1,4,0,7,8,2,5,7,0,9,3,6,8,9,0] : Array Nat).getD (5*x.val+y.val) 0

def adjacent (x y : Vertex) : Bool :=
  ((x.val + 1) % 5 == y.val) || ((y.val + 1) % 5 == x.val)

def marked (z : Mask) (x y : Vertex) : Bool := z.val.testBit (pairIndex x y)

def weight (z : Mask) : Nat := ((List.range 10).filter (fun i => z.val.testBit i)).length

def FitsOutside {R : Type*} [Zero R] [One R] (M : Matrix Vertex Vertex R) (z : Mask) : Prop :=
  ∀ x y, x ≠ y → marked z x y = false → M x y = if adjacent x y then 1 else 0

/-- Packed base-five row and column witnesses. The integer generator in
cycle-rigidity.mjs reconstructs them. Lean checks each prescribed entry. -/
private def table1 : Array Nat := #[
  5,20,5,20,5,20,5,20,5,11,5,11,5,11,5,11,5,20,5,20,5,20,5,20,5,17,5,17,5,17,5,0,
  5,20,5,20,5,20,5,20,5,11,5,11,5,11,5,0,5,20,5,20,5,20,5,0,5,17,5,0,5,0,0,0,
  5,20,5,20,5,20,5,20,5,11,5,11,5,11,5,0,5,20,5,20,5,20,5,0,5,17,5,0,5,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,20,5,11,5,11,5,11,5,0,5,20,5,20,5,20,5,0,5,23,5,0,5,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,20,5,11,5,11,5,11,5,0,5,20,5,20,5,20,5,0,5,17,5,0,5,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,20,5,11,5,11,5,11,5,0,5,20,5,20,5,20,5,0,5,17,5,0,5,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,20,5,20,5,0,5,11,5,0,5,0,0,0,5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,20,5,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def table2 : Array Nat := #[
  105,355,105,355,105,355,105,355,290,446,290,446,290,446,290,0,105,485,105,485,105,485,105,0,290,488,290,0,290,0,0,0,
  105,355,105,355,105,355,105,0,420,446,420,0,420,0,0,0,105,485,105,0,105,0,0,0,420,0,0,0,0,0,0,0,
  235,235,235,235,235,235,235,0,290,446,290,0,290,0,0,0,485,485,485,0,485,0,0,0,290,0,0,0,0,0,0,0,
  235,235,235,0,235,0,0,0,176,0,0,0,0,0,0,0,485,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,355,105,355,105,355,105,0,540,446,540,0,540,0,0,0,105,579,105,0,105,0,0,0,540,0,0,0,0,0,0,0,
  105,355,105,0,105,0,0,0,420,0,0,0,0,0,0,0,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  235,235,235,0,235,0,0,0,540,0,0,0,0,0,0,0,540,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  235,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,355,105,355,105,355,105,0,290,332,290,0,290,0,0,0,105,577,105,0,105,0,0,0,290,0,0,0,0,0,0,0,
  105,355,105,0,105,0,0,0,420,0,0,0,0,0,0,0,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  290,551,290,0,290,0,0,0,290,0,0,0,0,0,0,0,290,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  176,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,355,105,0,105,0,0,0,540,0,0,0,0,0,0,0,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  540,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,355,105,355,105,355,105,0,290,332,290,0,290,0,0,0,105,485,105,0,105,0,0,0,290,0,0,0,0,0,0,0,
  105,355,105,0,105,0,0,0,176,0,0,0,0,0,0,0,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  235,235,235,0,235,0,0,0,290,0,0,0,0,0,0,0,485,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  235,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,355,105,0,105,0,0,0,176,0,0,0,0,0,0,0,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  235,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,355,105,0,105,0,0,0,290,0,0,0,0,0,0,0,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  290,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def table3 : Array Nat := #[
  3680,8660,2410,8660,3680,8660,2410,0,10865,10867,10865,0,10865,0,0,0,9930,14648,2410,0,9930,0,0,0,10865,0,0,0,0,0,0,0,
  3680,14646,0,0,3680,0,0,0,10351,0,0,0,0,0,0,0,9930,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  6961,14646,0,0,0,0,0,0,6961,0,0,0,0,0,0,0,11941,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  5691,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3680,14646,12720,0,3680,0,0,0,10351,0,0,0,0,0,0,0,12720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  13211,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  6470,9152,6470,0,0,0,0,0,6961,0,0,0,0,0,0,0,6470,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  6961,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  12720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3680,8660,2410,0,3680,0,0,0,6961,0,0,0,0,0,0,0,9930,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  6961,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  6470,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def word (n : Nat) (z : Mask) : Nat :=
  (if n = 1 then table1 else if n = 2 then table2 else table3).getD z.val 0

private def digit (w j : Nat) : Vertex :=
  ⟨(w / 5^j) % 5, Nat.mod_lt _ (by decide)⟩

private def rows (n : Nat) (z : Mask) (i : Fin n) : Vertex := digit (word n z) i.val
private def cols (n : Nat) (z : Mask) (i : Fin n) : Vertex := digit (word n z) (n+i.val)

private abbrev Good (z : Mask) (x y : Vertex) (bit : Bool) : Prop :=
  x ≠ y ∧ marked z x y = false ∧ adjacent x y = bit

private abbrev G (n : Nat) (z : Mask) (i j : Fin n) (bit : Bool) : Prop :=
  Good z (rows n z i) (cols n z j) bit

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem oneCertificate : ∀ z : Mask, weight z ≤ 4 → G 1 z 0 0 true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem twoCertificate : ∀ z : Mask, weight z ≤ 3 →
    G 2 z 0 0 true ∧ G 2 z 1 1 true ∧ G 2 z 1 0 false := by
  decide +kernel

/-- These are the five rotations of the two disjoint chords (0,3) and (2,4). -/
def exceptional (z : Mask) : Bool := [34,66,68,260,288].contains z.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem threeCertificate : ∀ z : Mask,
    (weight z ≤ 1 ∨ (weight z = 2 ∧ exceptional z = false)) →
    G 3 z 0 0 true ∧ G 3 z 1 1 true ∧ G 3 z 2 2 true ∧
    G 3 z 1 0 false ∧ G 3 z 2 0 false ∧ G 3 z 2 1 false := by
  decide +kernel

variable {F : Type*} [Field F]

private theorem prescribed {M : Matrix Vertex Vertex F} {z : Mask} (fit : FitsOutside M z)
    {x y : Vertex} {b : Bool} (good : Good z x y b) :
    M x y = if b then 1 else 0 := by
  rw [fit x y good.1 good.2.1, good.2.2]

private theorem rank_from_minor (M : Matrix Vertex Vertex F) (z : Mask) (n : Nat)
    (unit : (M.submatrix (rows n z) (cols n z)).det ≠ 0) : n ≤ M.rank := by
  have bound := M.rank_submatrix_le (rows n z) (cols n z)
  rw [Matrix.rank_of_det_ne_zero unit, Fintype.card_fin] at bound
  exact bound

private theorem rank_three_certified (M : Matrix Vertex Vertex F) (z : Mask)
    (fit : FitsOutside M z) (small : weight z ≤ 1 ∨ (weight z = 2 ∧ exceptional z = false)) :
    3 ≤ M.rank := by
  obtain ⟨a,b,c,d,e,f⟩ := threeCertificate z small
  have h00 : M (rows 3 z 0) (cols 3 z 0) = 1 := prescribed fit a
  have h11 : M (rows 3 z 1) (cols 3 z 1) = 1 := prescribed fit b
  have h22 : M (rows 3 z 2) (cols 3 z 2) = 1 := prescribed fit c
  have h10 : M (rows 3 z 1) (cols 3 z 0) = 0 := prescribed fit d
  have h20 : M (rows 3 z 2) (cols 3 z 0) = 0 := prescribed fit e
  have h21 : M (rows 3 z 2) (cols 3 z 1) = 0 := prescribed fit f
  apply rank_from_minor M z 3
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, h00, h11, h22, h10, h20, h21]


/-- At rank at most two, every two-error mask is one of the five rotations. -/
theorem two_error_shapes (M : Matrix Vertex Vertex F) (z : Mask) (fit : FitsOutside M z)
    (rankBound : M.rank ≤ 2) (cost : weight z = 2) : exceptional z = true := by
  cases h : exceptional z with
  | true => rfl
  | false =>
    have lower := rank_three_certified M z fit (Or.inr ⟨cost,h⟩)
    omega

/-- Each bound tolerates an arbitrary matrix diagonal and either orientation
of every marked pair. The same certificates work in every field. -/
theorem forced_ranks (M : Matrix Vertex Vertex F) (z : Mask) (fit : FitsOutside M z) :
    (weight z ≤ 4 → 1 ≤ M.rank) ∧ (weight z ≤ 3 → 2 ≤ M.rank) ∧
      (weight z ≤ 1 → 3 ≤ M.rank) := by
  refine ⟨?_,?_,?_⟩
  · intro small
    have h00 : M (rows 1 z 0) (cols 1 z 0) = 1 := prescribed fit (oneCertificate z small)
    apply rank_from_minor M z 1
    simp [Matrix.det_fin_one, Matrix.submatrix_apply, h00]
  · intro small
    obtain ⟨a,b,c⟩ := twoCertificate z small
    have h00 : M (rows 2 z 0) (cols 2 z 0) = 1 := prescribed fit a
    have h11 : M (rows 2 z 1) (cols 2 z 1) = 1 := prescribed fit b
    have h10 : M (rows 2 z 1) (cols 2 z 0) = 0 := prescribed fit c
    apply rank_from_minor M z 2
    simp [Matrix.det_fin_two, Matrix.submatrix_apply, h00, h11, h10]
  · exact fun small => rank_three_certified M z fit (Or.inl small)

private theorem reconstruct (M : Matrix Vertex Vertex F) (rankBound : M.rank ≤ 2)
    (h04 : M 0 4 = 1) (h02 : M 0 2 = 0) (h14 : M 1 4 = 0) (h12 : M 1 2 = 1)
    (x y : Vertex) : M x y = M x 4 * M 0 y + M x 2 * M 1 y := by
  let rr : Fin 3 → Vertex := ![0,1,x]
  let cc : Fin 3 → Vertex := ![4,2,y]
  let B := M.submatrix rr cc
  have small : B.rank ≤ 2 := (M.rank_submatrix_le rr cc).trans rankBound
  have hz : B.det = 0 := by
    by_contra nz
    rw [Matrix.rank_of_det_ne_zero nz, Fintype.card_fin] at small
    omega
  have polynomial : M x y - M 1 y * M x 2 - M 0 y * M x 4 = 0 := by
    simpa [B,rr,cc,Matrix.det_fin_three,Matrix.submatrix_apply,h04,h02,h14,h12] using hz
  linear_combination polynomial

def extremalMatrix (a c : F) : Matrix Vertex Vertex F :=
  !![a-1,1,0,a,1; 1,-1,1,0,0; 0,1,c-1,1,c; a,0,1,a,1; 1,0,c,1,c]

/-- On the representative two-chord mask, even a matrix with unrestricted
directed errors has a symmetric one-parameter form. -/
theorem extremal_parameters (M : Matrix Vertex Vertex F) (rankBound : M.rank ≤ 2)
    (fit : FitsOutside M 260) :
    ∃ a c : F, a * c = 1 ∧ M = extremalMatrix a c := by
  have h01 : M 0 1 = 1 := prescribed fit (show Good 260 0 1 true by decide +kernel)
  have h02 : M 0 2 = 0 := prescribed fit (show Good 260 0 2 false by decide +kernel)
  have h04 : M 0 4 = 1 := prescribed fit (show Good 260 0 4 true by decide +kernel)
  have h10 : M 1 0 = 1 := prescribed fit (show Good 260 1 0 true by decide +kernel)
  have h12 : M 1 2 = 1 := prescribed fit (show Good 260 1 2 true by decide +kernel)
  have h13 : M 1 3 = 0 := prescribed fit (show Good 260 1 3 false by decide +kernel)
  have h14 : M 1 4 = 0 := prescribed fit (show Good 260 1 4 false by decide +kernel)
  have h20 : M 2 0 = 0 := prescribed fit (show Good 260 2 0 false by decide +kernel)
  have h21 : M 2 1 = 1 := prescribed fit (show Good 260 2 1 true by decide +kernel)
  have h23 : M 2 3 = 1 := prescribed fit (show Good 260 2 3 true by decide +kernel)
  have h31 : M 3 1 = 0 := prescribed fit (show Good 260 3 1 false by decide +kernel)
  have h32 : M 3 2 = 1 := prescribed fit (show Good 260 3 2 true by decide +kernel)
  have h34 : M 3 4 = 1 := prescribed fit (show Good 260 3 4 true by decide +kernel)
  have h40 : M 4 0 = 1 := prescribed fit (show Good 260 4 0 true by decide +kernel)
  have h41 : M 4 1 = 0 := prescribed fit (show Good 260 4 1 false by decide +kernel)
  have h43 : M 4 3 = 1 := prescribed fit (show Good 260 4 3 true by decide +kernel)
  let a := M 0 3
  let c := M 2 4
  have row := reconstruct M rankBound h04 h02 h14 h12
  have ca : c * a = 1 := by simpa [a,c,h23,h13] using (row 2 3).symm
  have ac : a * c = 1 := (mul_comm a c).trans ca
  have h11 : M 1 1 = -1 := by
    have eq : (0:F) = 1 + M 1 1 := by simpa [h31,h34,h01,h32] using row 3 1
    linear_combination -eq
  have r30 : M 3 0 = M 0 0 + 1 := by simpa [h34,h32,h10] using row 3 0
  have h33 : M 3 3 = a := by simpa [a,h34,h32,h13] using row 3 3
  have r41 : M 4 4 = M 4 2 := by
    have eq : (0:F) = M 4 4 - M 4 2 := by
      simpa [h41,h01,h11,sub_eq_add_neg] using row 4 1
    linear_combination -eq
  have r43 : M 4 4 * a = 1 := by simpa [a,h43,h13] using (row 4 3).symm
  have h44 : M 4 4 = c := by
    calc
      M 4 4 = M 4 4 * (a*c) := by rw [ac,mul_one]
      _ = (M 4 4 * a) * c := (mul_assoc _ _ _).symm
      _ = c := by rw [r43,one_mul]
  have h42 : M 4 2 = c := r41.symm.trans h44
  have h22 : M 2 2 = c-1 := by
    have eq : (1:F) = c - M 2 2 := by simpa [c,h21,h01,h11,sub_eq_add_neg] using row 2 1
    linear_combination eq
  have r20 : c * M 0 0 = 1-c := by
    have eq : (0:F) = c * M 0 0 + (c-1) := by simpa [c,h20,h22,h10] using row 2 0
    linear_combination -eq
  have h00 : M 0 0 = a-1 := by
    calc
      M 0 0 = (a*c) * M 0 0 := by rw [ac,one_mul]
      _ = a * (c * M 0 0) := mul_assoc _ _ _
      _ = a-1 := by rw [r20,mul_sub,mul_one,ac]
  have h30 : M 3 0 = a := by simpa [h00] using r30
  refine ⟨a,c,ac,?_⟩
  ext x y
  fin_cases x <;> fin_cases y <;> first | rfl | assumption

/-- Every parameter pair with a*c=1 actually attains the two errors. -/
theorem extremal_realized (a c : F) (ac : a*c = 1) :
    (extremalMatrix a c).rank = 2 ∧ FitsOutside (extremalMatrix a c) 260 ∧ a ≠ 0 ∧ c ≠ 0 := by
  let L : Matrix Vertex (Fin 2) F := !![1,0; 0,1; c,c-1; 1,1; c,c]
  let R : Matrix (Fin 2) Vertex F := !![a-1,1,0,a,1; 1,-1,1,0,0]
  have ca : c*a = 1 := (mul_comm c a).trans ac
  have factor : L * R = extremalMatrix a c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L,R,extremalMatrix,Matrix.mul_apply,Fin.sum_univ_two,mul_sub,ca] <;> ring
  have upper : (extremalMatrix a c).rank ≤ 2 := by
    rw [← factor]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_width L)
  have fit : FitsOutside (extremalMatrix a c) 260 := by
    intro x y ne clean
    fin_cases x <;> fin_cases y <;>
      first
      | exact (ne rfl).elim
      | exact False.elim ((by decide : true ≠ false) (show true = false from clean))
      | rfl
  have lower := (forced_ranks (extremalMatrix a c) 260 fit).2.1 (by decide +kernel)
  refine ⟨le_antisymm upper lower,fit,?_,?_⟩
  · intro ha
    simp [ha] at ac
  · intro hc
    simp [hc] at ac

private def L0 : Matrix Vertex (Fin 0) ℤ := 0
private def R0 : Matrix (Fin 0) Vertex ℤ := 0
private def L1 : Matrix Vertex (Fin 1) ℤ := !![1; 1; 0; 0; 0]
private def R1 : Matrix (Fin 1) Vertex ℤ := !![1,1,0,0,0]
private def L2 : Matrix Vertex (Fin 2) ℤ := !![1,0; -1,1; 1,0; 0,1; 0,1]
private def R2 : Matrix (Fin 2) Vertex ℤ := !![0,1,0,1,1; 1,0,1,1,1]
private def L3 : Matrix Vertex (Fin 3) ℤ := !![1,0,0; 0,1,0; 0,0,1; 1,1,0; 0,1,1]
private def R3 : Matrix (Fin 3) Vertex ℤ := !![-1,1,0,0,1; 1,-1,1,0,0; 0,1,-1,1,0]

private theorem integers0 : FitsOutside (L0 * R0) 665 := by unfold FitsOutside; decide +kernel
private theorem integers1 : FitsOutside (L1 * R1) 664 := by unfold FitsOutside; decide +kernel
private theorem integers2 : FitsOutside (L2 * R2) 260 := by unfold FitsOutside; decide +kernel
private theorem integers3 : FitsOutside (L3 * R3) 0 := by unfold FitsOutside; decide +kernel

private theorem lift_factorization (r : Nat) (L : Matrix Vertex (Fin r) ℤ)
    (R : Matrix (Fin r) Vertex ℤ) (z : Mask) (fit : FitsOutside (L * R) z) :
    ∃ M : Matrix Vertex Vertex F, M.rank ≤ r ∧ FitsOutside M z := by
  let A : Matrix Vertex (Fin r) F := fun x i => (L x i : F)
  let B : Matrix (Fin r) Vertex F := fun i y => (R i y : F)
  refine ⟨A * B,(Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A),?_⟩
  intro x y ne clean
  have entry : (A * B) x y = (((L * R) x y : ℤ) : F) := by
    simp [Matrix.mul_apply, A, B]
  rw [entry,fit x y ne clean]
  cases adjacent x y <;> simp

/-- All masks that contain the erroneous pairs cost at least m, and a
rank-at-most-r matrix attains that cost. -/
def Optimal (F : Type*) [Field F] (r m : Nat) : Prop :=
  (∀ (M : Matrix Vertex Vertex F) (z : Mask), M.rank ≤ r → FitsOutside M z → m ≤ weight z) ∧
  ∃ (M : Matrix Vertex Vertex F) (z : Mask), M.rank ≤ r ∧ FitsOutside M z ∧ weight z = m

/-- The exact arbitrary-field fitting-rank versus unordered-error profile of C5. -/
theorem exact_profile (F : Type*) [Field F] :
    Optimal F 0 5 ∧ Optimal F 1 4 ∧ Optimal F 2 2 ∧ Optimal F 3 0 := by
  have low₀ (M : Matrix Vertex Vertex F) (z : Mask) (hr : M.rank ≤ 0) (fit : FitsOutside M z) :
      5 ≤ weight z := by
    have h := (forced_ranks M z fit).1
    omega
  have low₁ (M : Matrix Vertex Vertex F) (z : Mask) (hr : M.rank ≤ 1) (fit : FitsOutside M z) :
      4 ≤ weight z := by
    have h := (forced_ranks M z fit).2.1
    omega
  have low₂ (M : Matrix Vertex Vertex F) (z : Mask) (hr : M.rank ≤ 2) (fit : FitsOutside M z) :
      2 ≤ weight z := by
    have h := (forced_ranks M z fit).2.2
    omega
  obtain ⟨M0,h0,f0⟩ := lift_factorization (F := F) 0 L0 R0 665 integers0
  obtain ⟨M1,h1,f1⟩ := lift_factorization (F := F) 1 L1 R1 664 integers1
  obtain ⟨M2,h2,f2⟩ := lift_factorization (F := F) 2 L2 R2 260 integers2
  obtain ⟨M3,h3,f3⟩ := lift_factorization (F := F) 3 L3 R3 0 integers3
  exact ⟨⟨low₀,M0,665,h0,f0,by decide +kernel⟩,
    ⟨low₁,M1,664,h1,f1,by decide +kernel⟩,
    ⟨low₂,M2,260,h2,f2,by decide +kernel⟩,
    ⟨fun _ z _ _ => Nat.zero_le (weight z),M3,0,h3,f3,by decide +kernel⟩⟩

theorem higher_ranks (F : Type*) [Field F] (r : Nat) (hr : 3 ≤ r) : Optimal F r 0 := by
  obtain ⟨M,z,bound,fit,cost⟩ := (exact_profile F).2.2.2.2
  exact ⟨fun _ z _ _ => Nat.zero_le (weight z), M,z,bound.trans hr,fit,cost⟩

#print axioms higher_ranks
#print axioms extremal_realized
#print axioms extremal_parameters
#print axioms two_error_shapes
#print axioms forced_ranks
#print axioms exact_profile

end FiveCycleRigidity
