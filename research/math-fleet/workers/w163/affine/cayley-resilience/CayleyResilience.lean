import Std

namespace W163.CayleyResilience

def edge (f u v : Bool) : Bool := (f ^^ u) ^^ v
def tri (a b c : Bool) : Bool := (a ^^ b) ^^ c
def four (a b c d : Bool) : Bool := ((a ^^ b) ^^ c) ^^ d

-- Graph triangle on an unedited switched Cayley coset.
theorem triangle_switch (a b c u v w : Bool) :
    tri (edge a u v) (edge b u w) (edge c v w) = tri a b c := by
  cases a <;> cases b <;> cases c <;>
    cases u <;> cases v <;> cases w <;> decide

-- Opposite sides of the 2+2 product grid have the same difference.
theorem grid_cancel (a b u v w z : Bool) :
    four (edge a u v) (edge b v w) (edge a w z) (edge b z u) = false := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    cases w <;> cases z <;> decide

theorem old_tetrahedron (ab ac ad bc bd cd : Bool) :
    four (tri ab ac bc) (tri ab ad bd) (tri ac ad cd) (tri bc bd cd) = false := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;>
    cases bd <;> cases cd <;> decide

theorem matching_3_1 (a b c u v w : Bool) :
    (tri a b c ^^ tri (edge a u v) (edge b u w) (edge c v w)) = false := by
  rw [triangle_switch]
  cases tri a b c <;> decide

-- Paired summands in the off-diagonal square of the Cayley matrix.
theorem convolution_pair (a b : Bool) : ((a && b) ^^ (b && a)) = false := by
  cases a <;> cases b <;> decide

theorem diagonal_term (a : Bool) : (a && a) = a := by
  cases a <;> decide

-- The full mixed quadratic coefficient is unchanged by row/column potentials.
-- Higher dimensions iterate the same cancellation on each two-variable face.
theorem mixed_coefficient (a b c d u v w z : Bool) :
    four (edge a u w) (edge b u z) (edge c v w) (edge d v z) =
      four a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases u <;> cases v <;> cases w <;> cases z <;> decide

-- Each coset carries a count of edited internal edges. A nonempty list
-- with fewer total edits than cosets contains an unedited coset.
def totalEdits : List Nat → Nat
  | [] => 0
  | n :: ns => n + totalEdits ns

def cleanCount : List Nat → Nat
  | [] => 0
  | n :: ns => (if n = 0 then 1 else 0) + cleanCount ns

theorem coset_count_bound (rows : List Nat) :
    rows.length ≤ totalEdits rows + cleanCount rows := by
  induction rows with
  | nil => decide
  | cons n ns ih =>
      cases n with
      | zero => simp [totalEdits, cleanCount] <;> omega
      | succ n => simp [totalEdits, cleanCount] <;> omega

theorem clean_positive (rows : List Nat) (h : totalEdits rows < rows.length) :
    0 < cleanCount rows := by
  have hb := coset_count_bound rows
  omega

#print axioms triangle_switch
#print axioms grid_cancel
#print axioms old_tetrahedron
#print axioms matching_3_1
#print axioms convolution_pair
#print axioms diagonal_term
#print axioms mixed_coefficient
#print axioms coset_count_bound
#print axioms clean_positive

end W163.CayleyResilience
