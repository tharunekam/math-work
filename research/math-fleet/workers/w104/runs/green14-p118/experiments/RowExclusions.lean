import PropagationSound

namespace Green14Packed.Sweep.RowExclusions

/-- A pair exclusion records that two possible red positions cannot both be red. -/
def Incompatible (c : Nat → Bool) (p q : Nat) : Prop :=
  c p = true → c q = true → False

/-- A ternary exclusion covers the three positions of a red progression. -/
def TripleExcluded (c : Nat → Bool) (p q r : Nat) : Prop :=
  c p = true → c q = true → c r = true → False

theorem progression_excludes {c : Nat → Bool} (nr : NoRedTriples c)
    (a d : Nat) (positive : 0 < d) (inside : a + 2*d < 218) :
    TripleExcluded c a (a+d) (a+2*d) := by
  intro x y z
  exact nr a d positive inside ⟨x,y,z⟩

theorem fixed_neighbor {c : Nat → Bool} {p q r : Nat}
    (red : c r = true) (triangle : TripleExcluded c p q r) : Incompatible c p q := by
  intro one two
  exact triangle one two red

theorem exclude_pair_from_row {c : Nat → Bool} (nb : NoBlueRuns c)
    (a d p q : Nat) (positive : 0 < d) (inside : a + 14*d < 218)
    (row : ∀ j : Fin 15, let x := a+j.val*d
      c x = false ∨ Incompatible c p x ∨ Incompatible c q x ∨ TripleExcluded c p q x) :
    Incompatible c p q := by
  intro redP redQ
  obtain ⟨j, red⟩ := nb a d positive inside
  rcases row j with blue | left | right | triple
  · rw [blue] at red
    contradiction
  · exact left redP red
  · exact right redQ red
  · exact triple redP redQ red

theorem common_neighbor_blue {c : Nat → Bool} (nb : NoBlueRuns c)
    (a d p : Nat) (positive : 0 < d) (inside : a + 14*d < 218)
    (row : ∀ j : Fin 15, let x := a+j.val*d
      c x = false ∨ Incompatible c p x) : c p = false := by
  cases h : c p with
  | false => rfl
  | true =>
    obtain ⟨j, red⟩ := nb a d positive inside
    rcases row j with blue | exc
    · rw [blue] at red
      contradiction
    · exact False.elim (exc h red)

#print axioms exclude_pair_from_row
#print axioms common_neighbor_blue
end Green14Packed.Sweep.RowExclusions
