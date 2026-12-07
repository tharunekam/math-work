import Init

namespace W102.Root112ThirdCycle

def add (x y : Nat) : Nat :=
  ((List.range 7).map fun i => ((x / 3^i + y / 3^i) % 3) * 3^i).sum

def neg (x : Nat) : Nat :=
  ((List.range 7).map fun i => ((2 * (x / 3^i)) % 3) * 3^i).sum

def projective (x : Nat) : Nat := min x (neg x)

def arms (x t : Nat) : List Nat :=
  [projective x, projective (add x t), projective (add x (neg t))]

def candidates (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 35
  | 1 => 58
  | 2 => 135
  | 3 => 89
  | 4 => 166
  | _ => 189

def hostAxes : List Nat :=
  [35, 89, 112, 135, 755, 778, 801, 832, 855, 890, 909, 944, 967]

def signedValue (i : Fin 6) (d : Nat) : Nat :=
  if d ∈ arms 35 112 then 112
  else if d ∈ arms 112 1637 then 1637
  else if d ∈ arms (projective 1637) (candidates i) then candidates i
  else 0

def agrees (signed : Nat → Nat) (i : Fin 6) : Prop :=
  ∀ d, d ∈ hostAxes → signed d = signedValue i d

theorem first_two_orbits :
    arms 35 112 = [35, 135, 89] ∨ arms 35 112 = [35, 89, 135] := by
  decide

theorem third_orbit_in_a_two_step_cycle :
    projective 1637 = 832 ∧ neg 35 = 58 ∧ neg 89 = 166 ∧ neg 135 = 189 := by
  decide

theorem nonshort_890_selects_two_orientations :
    ∀ i : Fin 6, signedValue i 890 ≠ 0 → i = 0 ∨ i = 1 := by
  decide

theorem protected_pair_selects_two_tables {signed : Nat → Nat}
    (cycle : ∃ i : Fin 6, agrees signed i) (nonshort : signed 890 ≠ 0) :
    agrees signed 0 ∨ agrees signed 1 := by
  obtain ⟨i, hi⟩ := cycle
  have h890 := hi 890 (by decide)
  have positive : signedValue i 890 ≠ 0 := by
    intro hz
    exact nonshort (h890.trans hz)
  rcases nonshort_890_selects_two_orientations i positive with h | h
  · subst i
    exact Or.inl hi
  · subst i
    exact Or.inr hi

theorem surviving_tables_have_four_shorts :
    ∀ i : Fin 6, i = 0 ∨ i = 1 →
      signedValue i 755 = 0 ∧ signedValue i 778 = 0 ∧
      signedValue i 909 = 0 ∧ signedValue i 967 = 0 := by
  decide

theorem root_forces_four_shorts {signed : Nat → Nat}
    (cycle : ∃ i : Fin 6, agrees signed i) (nonshort : signed 890 ≠ 0) :
    signed 755 = 0 ∧ signed 778 = 0 ∧ signed 909 = 0 ∧ signed 967 = 0 := by
  obtain ⟨i, hi⟩ := cycle
  have h890 := hi 890 (by decide)
  have positive : signedValue i 890 ≠ 0 := by
    intro hz
    exact nonshort (h890.trans hz)
  obtain ⟨a,b,c,d⟩ := surviving_tables_have_four_shorts i
    (nonshort_890_selects_two_orientations i positive)
  exact ⟨(hi 755 (by decide)).trans a, (hi 778 (by decide)).trans b,
         (hi 909 (by decide)).trans c, (hi 967 (by decide)).trans d⟩

end W102.Root112ThirdCycle
