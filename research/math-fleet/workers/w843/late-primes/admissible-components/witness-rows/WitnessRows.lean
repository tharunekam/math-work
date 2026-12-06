import Component

/-! Finite certificates for a missing residue, using divisibility and cardinality. -/
namespace Fleet687.Component.WitnessRows

def Missing (points : List Nat) (p : Nat) : Prop :=
  ∃ r : Fin p, ∀ n ∈ points, n % p ≠ r.val

/-- A list shorter than the initial segment cannot contain every index. -/
theorem missingIndex (values : List Nat) (p : Nat) (short : values.length < p) :
    ∃ r : Nat, r < p ∧ r ∉ values := by
  induction p generalizing values with
  | zero => omega
  | succ p ih =>
    by_cases last : p ∈ values
    · have positive := List.length_pos_of_mem last
      have shorter : (values.erase p).length < p := by
        rw [List.length_erase_of_mem last]
        omega
      obtain ⟨r, small, absent⟩ := ih (values.erase p) shorter
      exact ⟨r, by omega, fun present =>
        absent ((List.mem_erase_of_ne (Nat.ne_of_lt small)).2 present)⟩
    · exact ⟨p, Nat.lt_succ_self p, last⟩

theorem missingOfLength {points : List Nat} {p : Nat} (short : points.length < p) :
    Missing points p := by
  have lengthBound : (points.map (fun n => n % p)).length < p := by
    simpa only [List.length_map] using short
  obtain ⟨r, small, absent⟩ := missingIndex _ p lengthBound
  refine ⟨⟨r, small⟩, ?_⟩
  intro n member equal
  apply absent
  exact List.mem_map.mpr ⟨n, member, equal⟩

/-- A residue absent modulo a divisor remains absent modulo every positive multiple. -/
theorem missingOfDivisor {points : List Nat} {q p : Nat} (positive : 0 < p)
    (divides : q ∣ p) (miss : Missing points q) : Missing points p := by
  obtain ⟨r, absent⟩ := miss
  refine ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_of_dvd positive divides)⟩, ?_⟩
  intro n member equal
  apply absent n member
  calc
    n % q = (n % p) % q := (Nat.mod_mod_of_dvd n divides).symm
    _ = r.val % q := congrArg (fun k => k % q) equal
    _ = r.val := Nat.mod_eq_of_lt r.isLt

abbrev Rows := List (Nat × Nat)

def Checks (points : List Nat) (rows : Rows) : Bool :=
  rows.all fun row => decide (row.2 < row.1) && points.all (fun n => n % row.1 != row.2)

def Sound (points : List Nat) (rows : Rows) : Prop :=
  ∀ row ∈ rows, Missing points row.1

theorem soundOfCheck {points : List Nat} {rows : Rows} (checked : Checks points rows = true) :
    Sound points rows := by
  intro row member
  have valid := List.all_eq_true.mp checked row member
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at valid
  exact ⟨⟨row.2, valid.1⟩, valid.2⟩

theorem soundAppend {points : List Nat} {left right : Rows}
    (a : Sound points left) (b : Sound points right) : Sound points (left ++ right) := by
  intro row member
  rcases List.mem_append.mp member with first | second
  · exact a row first
  · exact b row second

def Covers (size : Nat) (rows : Rows) : Bool :=
  (List.range (size+1)).all fun p =>
    if 1 < p ∧ p % 2 = 1 then rows.any (fun row => decide (p % row.1 = 0)) else true

theorem avoidsOddOfRows {points : List Nat} {rows : Rows}
    (sound : Sound points rows) (covered : Covers points.length rows = true) : AvoidsOdd points := by
  intro p hp odd
  by_cases large : points.length < p
  · exact missingOfLength large
  · have inside : p ∈ List.range (points.length+1) := List.mem_range.mpr (by omega)
    have pass := List.all_eq_true.mp covered p inside
    simp only [if_pos (show 1 < p ∧ p % 2 = 1 from ⟨hp, odd⟩), List.any_eq_true,
      decide_eq_true_eq] at pass
    obtain ⟨row, member, divides⟩ := pass
    exact missingOfDivisor (by omega) (Nat.dvd_of_mod_eq_zero divides) (sound row member)

#print axioms missingIndex
#print axioms missingOfDivisor
#print axioms avoidsOddOfRows
end Fleet687.Component.WitnessRows
