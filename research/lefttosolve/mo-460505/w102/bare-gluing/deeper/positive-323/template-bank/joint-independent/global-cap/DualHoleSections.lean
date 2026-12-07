import Init

namespace W102.DualHoleSections

abbrev Coordinate := Fin 3
abbrev Point := Coordinate × Coordinate × Coordinate

def shortDirections : List Point :=
  [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]

def holeDirections : List Point :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

def leafDirections : List Point :=
  [(1, 1, 0), (1, 2, 0), (1, 0, 1), (1, 0, 2), (0, 1, 1), (0, 1, 2)]

def sectionSize (a b c : Coordinate) (points : List Point) : Nat :=
  (points.filter fun p =>
    (a.val * p.1.val + b.val * p.2.1.val + c.val * p.2.2.val) % 3 == 0).length

def qualifying (a b c : Coordinate) : Nat :=
  if (a.val * a.val + b.val * b.val + c.val * c.val) % 3 = 0 then 1 else 0

theorem local_section_table : ∀ a b c : Coordinate,
    let s := sectionSize a b c shortDirections
    let d := sectionSize a b c holeDirections
    let l := sectionSize a b c leafDirections
    (s = 4 ∧ d = 3 ∧ l = 6) ∨ (s = 0 ∧ d = 2 ∧ l = 2) ∨
      (s = 1 ∧ d = 0 ∧ l = 3) ∨ (s = 2 ∧ d = 1 ∧ l = 1) := by
  decide

theorem local_leaf_minus_hole : ∀ a b c : Coordinate,
    sectionSize a b c leafDirections =
      sectionSize a b c holeDirections + 3 * qualifying a b c := by
  decide

/-- Gluing two local dual forms across a common short vector only
requires that they agree on that vector. -/
def qualifyingRestrictions : List Point :=
  (0, 0, 0) :: [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2),
                (2, 2, 2), (2, 2, 1), (2, 1, 2), (2, 1, 1)]

theorem restriction_fibre_has_three : ∀ a b c : Coordinate,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ v : Coordinate,
    (qualifyingRestrictions.filter fun p =>
      (a.val * p.1.val + b.val * p.2.1.val + c.val * p.2.2.val) % 3 == v.val).length = 3 := by
  decide

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => f a + total f xs

theorem add_sections {α : Type} (leaves holes good : α → Nat) (hosts : List α)
    (known : ∀ h, h ∈ hosts → leaves h = holes h + 3 * good h) :
    total leaves hosts = total holes hosts + 3 * total good hosts := by
  induction hosts with
  | nil => rfl
  | cons a hs ih =>
    have head := known a (by simp)
    have tail := ih (fun h hh => known h (by simp [hh]))
    simp only [total] at *
    omega

theorem concentration_remainder (xs : List Nat)
    (twoValues : ∀ x, x ∈ xs → x = 36 ∨ x = 109) :
    ∃ k : Nat, total id xs = 36 * xs.length + 73 * k := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih (fun z hz => twoValues z (by simp [hz]))
    rcases twoValues x (by simp) with h | h
    · refine ⟨k, ?_⟩
      simp only [total, id_eq, List.length_cons]
      omega
    · refine ⟨k + 1, ?_⟩
      simp only [total, id_eq, List.length_cons]
      omega

theorem full_spectrum_has_intermediate_value (xs : List Nat)
    (n : xs.length = 1093) (sum : total id xs = 39676)
    (twoValues : ∀ x, x ∈ xs → x = 36 ∨ x = 109) : False := by
  obtain ⟨k, hk⟩ := concentration_remainder xs twoValues
  omega

end W102.DualHoleSections
