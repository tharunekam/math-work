import PinGraph

namespace Green14Packed.Sweep.RowExclusions

def AllBlue (c : Nat → Bool) : List Nat → Prop
  | [] => True
  | p :: ps => c p = false ∧ AllBlue c ps

theorem AllBlue.atPoint {c : Nat → Bool} {p : Nat} {ps : List Nat}
    (h : AllBlue c ps) (inside : p ∈ ps) : c p = false := by
  induction ps with
  | nil => simp at inside
  | cons x xs ih =>
    rcases List.mem_cons.mp inside with same | rest
    · subst p
      exact h.1
    · exact ih h.2 rest

theorem tripleForcesBlue {c : Nat → Bool} (nr : NoRedTriples c)
    (a b p : Nat) (flag : (geometricThirds a b).testBit p = true)
    (first : c a = true) (second : c b = true) : c p = false := by
  cases color : c p with
  | false => rfl
  | true => exact False.elim (geometricThirds_sound nr a b p flag first second color)

theorem binaryRow {c : Nat → Bool} (nb : NoBlueRuns c)
    (a d p q : Nat) (positive : 0 < d) (inside : a + 14*d < 218)
    (blue : List Nat) (marks : AllBlue c blue)
    (cover : ∀ j : Fin 15, let v := a+j.val*d; v=p ∨ v=q ∨ v ∈ blue)
    (rejected : c p = false) : c q = true := by
  obtain ⟨i, red⟩ := nb a d positive inside
  rcases cover i with first | second | known
  · rw [first, rejected] at red
    contradiction
  · rwa [second] at red
  · rw [AllBlue.atPoint marks known] at red
    contradiction

theorem forcesBlue {c : Nat → Bool} (p : Nat) (bad : c p = true → c p = false) :
    c p = false := by
  cases color : c p with
  | false => rfl
  | true =>
    have h := bad color
    rw [color] at h
    contradiction

#print axioms binaryRow
#print axioms tripleForcesBlue
#print axioms forcesBlue
end Green14Packed.Sweep.RowExclusions
