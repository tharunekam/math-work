import MemoResult

/-! An independently verified obstruction may close a board before its usual search instruction. -/
namespace W402.MemoProof

def Program.closeWhen (p : Program α witness) (forbidden : α → Bool) : Program α witness :=
  {p with decode := fun board position offset =>
    if forbidden board then some (.split [], offset) else p.decode board position offset}

theorem Program.check_closeWhen (p : Program α witness) (forbidden : α → Bool)
    (real invariant : α → Prop)
    (rejected : ∀ board, forbidden board = true → ¬ real board)
    (preserved : ∀ board position offset children after, invariant board →
      p.decode board position offset = some (.split children, after) →
      ∀ child ∈ children, invariant child)
    (covered : ∀ board position offset children after, invariant board →
      p.decode board position offset = some (.split children, after) →
      real board → ∃ child ∈ children, real child)
    (copied : ∀ old next image, p.embeds old next image = true → real next → real old)
    (fuel : Nat) (root : α) (nodes finalOffset : Nat) (stable : invariant root)
    (checked : (p.closeWhen forbidden).check fuel root nodes finalOffset = true) : ¬ real root := by
  apply (p.closeWhen forbidden).check_sound_on real invariant _ _ copied fuel root nodes finalOffset stable checked
  · intro board position offset children after valid decoded
    cases obstruction : forbidden board with
    | false =>
      exact preserved board position offset children after valid
        (by simpa only [closeWhen, obstruction, Bool.false_eq_true, if_false] using decoded)
    | true =>
      have identity : ((Action.split [] : Action α witness), offset) = (.split children, after) :=
        Option.some.inj (by simpa only [closeWhen, obstruction, if_true] using decoded)
      have eq : [] = children := Action.split.inj (congrArg Prod.fst identity)
      intro child member
      rw [← eq] at member
      exact (List.not_mem_nil member).elim
  · intro board position offset children after valid decoded actual
    cases obstruction : forbidden board with
    | false =>
      exact covered board position offset children after valid
        (by simpa only [closeWhen, obstruction, Bool.false_eq_true, if_false] using decoded) actual
    | true => exact (rejected board obstruction actual).elim

end W402.MemoProof

#print axioms W402.MemoProof.Program.check_closeWhen
