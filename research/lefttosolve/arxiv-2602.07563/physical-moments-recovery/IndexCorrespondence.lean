import Init

namespace W24.Recovery

/-- At rank `s+1`, W24 numbers the outer and inner rows from zero. -/
abbrev RowIndex (s : Nat) := { p : Nat × Nat // p.2 ≤ p.1 ∧ p.1 ≤ s }

/-- Coppersmith–Sorkin use the two denominator offsets with `a+b<s+1`. -/
abbrev Offset (s : Nat) := { p : Nat × Nat // p.1 + p.2 ≤ s }

def toOffset {s : Nat} (p : RowIndex s) : Offset s :=
  ⟨(p.val.2, s - p.val.1), by
    change p.val.2 + (s - p.val.1) ≤ s
    calc
      _ ≤ p.val.1 + (s - p.val.1) := Nat.add_le_add_right p.property.1 _
      _ = s := by rw [Nat.add_comm, Nat.sub_add_cancel p.property.2]⟩

def toRow {s : Nat} (p : Offset s) : RowIndex s :=
  ⟨(s - p.val.2, p.val.1), Nat.le_sub_of_add_le p.property, Nat.sub_le _ _⟩

theorem row_round_trip {s : Nat} (p : RowIndex s) : toRow (toOffset p) = p := by
  apply Subtype.ext
  exact Prod.ext (Nat.sub_sub_self p.property.2) rfl

theorem offset_round_trip {s : Nat} (p : Offset s) : toOffset (toRow p) = p := by
  apply Subtype.ext
  have h := Nat.le_trans (Nat.le_add_left p.val.2 p.val.1) p.property
  exact Prod.ext rfl (Nat.sub_sub_self h)

/-- On feasible boards both factors of the original reciprocal are preserved. -/
theorem reciprocal_factors {m n s : Nat} (hm : s+1 ≤ m) (hn : s+1 ≤ n) (p : RowIndex s) :
    (m - (p.val.2 + 1) + 1, n - (s + 1) + (p.val.1 + 1)) =
      (m - (toOffset p).val.1, n - (toOffset p).val.2) := by
  apply Prod.ext
  · have hlt := Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_trans p.property.1 p.property.2)) hm
    change (m - p.val.2 - 1) + 1 = m - p.val.2
    exact Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)
  · change n - (s + 1) + (p.val.1 + 1) = n - (s - p.val.1)
    apply Nat.eq_sub_of_add_eq
    calc
      _ = (n - (s + 1)) + ((s - p.val.1) + p.val.1 + 1) := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = n := by rw [Nat.sub_add_cancel p.property.2, Nat.sub_add_cancel hn]

#print axioms row_round_trip
#print axioms offset_round_trip
#print axioms reciprocal_factors

/-- The numerator identity used in the rectangular board expectation bound. -/
theorem triangular_increment (i : Nat) :
    (i + 1) * ((i + 1) + 1) = i * (i + 1) + 2 * (i + 1) := by
  change (i + 1) * (i + 2) = _
  rw [Nat.mul_add, Nat.mul_comm (i + 1) i, Nat.mul_comm (i + 1) 2]

def partialRowCount : Nat → Nat
  | 0 => 0
  | i + 1 => partialRowCount i + (i + 1)

/-- The number of terms after clearing the universal denominator at each partial row. -/
theorem partial_row_count (i : Nat) : 2 * partialRowCount i = i * (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [partialRowCount, Nat.mul_add, ih, triangular_increment]

#print axioms triangular_increment
#print axioms partial_row_count
end W24.Recovery
