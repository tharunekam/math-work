import Init

namespace Erdos107.Certificate

/-- The predicate holds at every index in the finite interval starting at `start`. -/
def Window (P : Nat → Prop) (start length : Nat) : Prop :=
  ∀ index : Fin length, P (start + index.val)

/-- Every consecutive window in the specified list satisfies the predicate. -/
def Covered (P : Nat → Prop) (start : Nat) : List Nat → Prop
  | [] => True
  | width :: rest => Window P start width ∧ Covered P (start + width) rest

theorem window_add_iff (P : Nat → Prop) (start left right : Nat) :
    Window P start (left + right) ↔ Window P start left ∧ Window P (start + left) right := by
  constructor
  · intro all
    constructor
    · intro i
      exact all ⟨i.val, by have := i.isLt; omega⟩
    · intro i
      have hi := i.isLt
      have h := all ⟨left + i.val, by omega⟩
      simpa only [Nat.add_assoc] using h
  · rintro ⟨first, second⟩ i
    have hi := i.isLt
    by_cases h : i.val < left
    · exact first ⟨i.val, h⟩
    · let j : Fin right := ⟨i.val - left, by omega⟩
      have same : (start + left) + j.val = start + i.val := by dsimp [j]; omega
      simpa only [same] using second j

/-- Arbitrary consecutive blocks cover their sum, including empty blocks. -/
theorem covered_iff_window (P : Nat → Prop) (widths : List Nat) (start : Nat) :
    Covered P start widths ↔ Window P start widths.sum := by
  induction widths generalizing start with
  | nil =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      trivial
  | cons width rest ih =>
    change (Window P start width ∧ Covered P (start + width) rest) ↔
      Window P start (width + rest.sum)
    rw [ih, window_add_iff]

#print axioms window_add_iff
#print axioms covered_iff_window

/-- The 31 blocks of the registered certificate cover exactly its 990 indices. -/
theorem covers_all_990 (P : Fin 990 → Prop) :
    Covered (fun n => P ⟨n % 990, Nat.mod_lt _ (by decide)⟩) 0
      (List.replicate 30 32 ++ [30]) ↔ ∀ i : Fin 990, P i := by
  rw [covered_iff_window]
  change (∀ i : Fin 990, P ⟨(0 + i.val) % 990, _⟩) ↔ ∀ i : Fin 990, P i
  constructor
  · intro all i
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt] using all i
  · intro all i
    exact all _

#print axioms covers_all_990

end Erdos107.Certificate
