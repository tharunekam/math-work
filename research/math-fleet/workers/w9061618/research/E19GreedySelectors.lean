import E19AffineGreedy

namespace E19GreedySelectors
open E19TwoPassGreedy

def Valid (rows : List (List Nat)) : Prop :=
  ∀ model ∈ rows, ∃ code, model.Perm (ordered model) ∧ E19Packed.good 12 (ordered model,code) = true

def test : List (List Nat) → Nat → Bool
  | [],tape => tape == 0
  | m :: rest,tape =>
    let priority := E19AffineGreedy.priorities[tape%64]?.getD []
    E19AffineGreedy.accepts [priority] m && test rest (tape/64)

theorem valid {rows : List (List Nat)} {tape : Nat} (ok : test rows tape = true) : Valid rows := by
  induction rows generalizing tape with
  | nil => intro m member; cases member
  | cons m rest ih =>
    have split := Bool.and_eq_true_iff.mp ok
    intro q member
    rcases List.mem_cons.mp member with eq | later
    · subst q
      exact E19AffineGreedy.sound split.1
    · exact ih split.2 q later

theorem append {left right : List (List Nat)} (a : Valid left) (b : Valid right) : Valid (left ++ right) := by
  intro m member
  rcases List.mem_append.mp member with ha | hb
  · exact a m ha
  · exact b m hb

end E19GreedySelectors
#print axioms E19GreedySelectors.valid
#print axioms E19GreedySelectors.append
