import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace RamseyTwoKeyWalsh

variable {F X Y A D : Type*} [Field F] [Fintype X] [Fintype Y]
  [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

/-- The signed rectangle computed from a full-row/keyed-column table U and
a keyed-row/full-column table V. -/
def keyed (a : X → A) (d : Y → D) (U : X → D → F) (V : A → Y → F) : Matrix X Y F :=
  Matrix.of (fun x y => U x (d y) * V (a x) y)

def left (a : X → A) (U : X → D → F) : Matrix X (A × D) F :=
  Matrix.of (fun x i => if i.1=a x then U x i.2 else 0)

def right (d : Y → D) (V : A → Y → F) : Matrix (A × D) Y F :=
  Matrix.of (fun i y => if i.2=d y then V i.1 y else 0)

omit [Fintype X] [Fintype Y] in
/-- Only the middle coordinate (a x,d y) survives in this matrix product. -/
theorem keyed_eq_mul (a : X → A) (d : Y → D) (U : X → D → F) (V : A → Y → F) :
    keyed a d U V = left a U * right d V := by
  classical
  ext x y
  simp [keyed,left,right, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

omit [Fintype X] in
/-- Off the consecutive bands, the smaller key sets control rank in all
fields, no matter how many full vertices are used. -/
theorem keyed_rank_le (a : X → A) (d : Y → D) (U : X → D → F) (V : A → Y → F) :
    (keyed a d U V).rank ≤ Fintype.card A * Fintype.card D := by
  rw [keyed_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa only [Fintype.card_prod] using (left a U).rank_le_card_width)

/-- A row duplicate and a column duplicate simultaneously save one bit.
This exact arithmetic identity gives the codimension of the output image
once the h-by-e kernel is counted. -/
theorem missing_entries (h e j l : ℕ) :
    (h+j)*(e+l)+h*e = (h+j)*e+h*(e+l)+j*l := by ring

end RamseyTwoKeyWalsh

#print axioms RamseyTwoKeyWalsh.keyed_eq_mul
#print axioms RamseyTwoKeyWalsh.keyed_rank_le
#print axioms RamseyTwoKeyWalsh.missing_entries
