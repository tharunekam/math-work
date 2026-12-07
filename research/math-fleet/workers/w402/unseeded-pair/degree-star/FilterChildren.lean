import MemoResult

/-! Restrict a verified split to a necessary computable condition on its children. -/

namespace W402.MemoProof

variable {α witness : Type}

def Program.filterChildren (program : Program α witness) (keep : α → Bool) : Program α witness :=
  { program with
      decode := fun root index offset =>
        match program.decode root index offset with
        | some (.split children, after) => some (.split (children.filter keep), after)
        | result => result }

private theorem Program.filterChildren_split (program : Program α witness) (keep : α → Bool)
    {root : α} {index offset after : Nat} {children : List α}
    (checked : (program.filterChildren keep).decode root index offset = some (.split children, after)) :
    ∃ original, program.decode root index offset = some (.split original, after) ∧
      children = original.filter keep := by
  cases source : program.decode root index offset with
  | none => simp [Program.filterChildren, source] at checked
  | some pair =>
    obtain ⟨step, next⟩ := pair
    cases step with
    | reuse earlier image => simp [Program.filterChildren, source] at checked
    | split original =>
      have equal : ((.split (original.filter keep), next) : Action α witness × Nat) =
          (.split children, after) := Option.some.inj (by
        simpa only [Program.filterChildren, source] using checked)
      have sameStep : (Action.split (original.filter keep) : Action α witness) = .split children :=
        congrArg Prod.fst equal
      have sameOffset : next = after := congrArg Prod.snd equal
      subst after
      exact ⟨original, by first | rfl | exact source, (Action.split.inj sameStep).symm⟩

theorem Program.filtered_check_sound (program : Program α witness) (keep : α → Bool)
    (real invariant : α → Prop)
    (necessary : ∀ node, real node → keep node = true)
    (preserved : ∀ x i offset children after, invariant x →
      program.decode x i offset = some (.split children, after) →
      ∀ child ∈ children, invariant child)
    (covered : ∀ x i offset children after, invariant x →
      program.decode x i offset = some (.split children, after) →
      real x → ∃ child ∈ children, real child)
    (copied : ∀ old next image, program.embeds old next image = true → real next → real old)
    (fuel : Nat) (root : α) (nodes finalOffset : Nat) (valid : invariant root)
    (checked : (program.filterChildren keep).check fuel root nodes finalOffset = true) : ¬ real root := by
  apply (program.filterChildren keep).check_sound_on real invariant _ _ copied
    fuel root nodes finalOffset valid checked
  · intro x i offset children after stable decoded child member
    obtain ⟨original, old, rfl⟩ := program.filterChildren_split keep decoded
    exact preserved x i offset original after stable old child (List.mem_filter.mp member).1
  · intro x i offset children after stable decoded actual
    obtain ⟨original, old, rfl⟩ := program.filterChildren_split keep decoded
    obtain ⟨child, member, realized⟩ := covered x i offset original after stable old actual
    exact ⟨child, List.mem_filter.mpr ⟨member, necessary child realized⟩, realized⟩

end W402.MemoProof

#print axioms W402.MemoProof.Program.filterChildren
#print axioms W402.MemoProof.Program.filtered_check_sound
