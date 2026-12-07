import Init

namespace W102.NativeHostTrees

abbrev Host := Nat × Nat
/-- The most recently selected signed host is at the front. -/
abbrev Prefix := List Host

/-- A branching node names a compulsory geometric support and its finite domain.
Every row in that domain has its own proof. An empty domain is allowed exactly
when the supplied covering evidence justifies it. -/
inductive Certificate (Covers : Prefix → Nat → List Nat → Prop)
    (Rejects : Prefix → Prop) : Prefix → Prop where
  | leaf {p : Prefix} (h : Rejects p) : Certificate Covers Rejects p
  | split {p : Prefix} (mark : Nat) (ids : List Nat)
      (h : Covers p mark ids)
      (below : ∀ id, id ∈ ids → Certificate Covers Rejects ((mark, id) :: p)) :
      Certificate Covers Rejects p

/-- Realizations may describe one fixed model or the existence of a model.
The cover must carry each realization into some enumerated child, and each
physical rejection must contradict realization of that precise prefix. -/
theorem Certificate.excludes
    {Covers : Prefix → Nat → List Nat → Prop} {Rejects Realizes : Prefix → Prop}
    (coverSound : ∀ p mark ids, Covers p mark ids → Realizes p →
      ∃ id, id ∈ ids ∧ Realizes ((mark, id) :: p))
    (leafSound : ∀ p, Rejects p → ¬ Realizes p)
    {p : Prefix} (proof : Certificate Covers Rejects p) : ¬ Realizes p := by
  induction proof with
  | leaf h => exact leafSound _ h
  | split mark ids h below ih =>
    intro live
    obtain ⟨id, member, child⟩ := coverSound _ mark ids h live
    exact ih id member child

/-- Nonemptiness of a signed prefix persists when a prescribed native row is
selected by the same model. This is the bridge to literal point/line semantics. -/
def Agrees {M : Type} (selects : M → Nat → Nat → Prop) (m : M) (p : Prefix) : Prop :=
  ∀ h, h ∈ p → selects m h.1 h.2

theorem agrees_cons {M : Type} {selects : M → Nat → Nat → Prop} {m : M}
    {p : Prefix} {mark id : Nat} (h : selects m mark id) (old : Agrees selects m p) :
    Agrees selects m ((mark, id) :: p) := by
  intro v hv
  rcases List.mem_cons.mp hv with hv | hv
  · subst v
    exact h
  · exact old v hv

/-- A geometric cover that selects a row on the model itself supplies the
recursive premise of `Certificate.excludes`. -/
theorem excludes_realization {M : Type} {selects : M → Nat → Nat → Prop}
    {Covers : Prefix → Nat → List Nat → Prop} {Rejects : Prefix → Prop}
    (m : M)
    (coverSound : ∀ p mark ids, Covers p mark ids → Agrees selects m p →
      ∃ id, id ∈ ids ∧ selects m mark id)
    (leafSound : ∀ p, Rejects p → ¬ Agrees selects m p)
    {p : Prefix} (proof : Certificate Covers Rejects p) : ¬ Agrees selects m p := by
  apply proof.excludes (Realizes := Agrees selects m) _ leafSound
  intro path mark ids covered matched
  obtain ⟨id, member, selected⟩ := coverSound path mark ids covered matched
  exact ⟨id, member, agrees_cons selected matched⟩

end W102.NativeHostTrees

