import RankedLimit

/-! Adjoin a root that requires infinitely many positive members of a prescribed sequence. -/

namespace OrdinalRay.RankedRequests

universe u v
variable {V : Type u} {I : Type v}

private def adjoinedRel (r : I → I → Prop) : Option I → Option I → Prop
  | some i, some j => r i j
  | some _, none => True
  | none, _ => False

private theorem over_wf (r : I → I → Prop) (hr : WellFounded r) : WellFounded (adjoinedRel r) := by
  have old (i : I) : Acc (adjoinedRel r) (some i) := by
    apply hr.induction i
    intro j ih
    constructor
    intro p hp
    cases p with
    | none => exact False.elim hp
    | some k => exact ih k hp
  constructor
  intro p
  cases p with
  | some i => exact old i
  | none =>
    constructor
    intro p hp
    cases p with
    | none => exact False.elim hp
    | some i => exact old i

private def newPos (D : RankedRequests V I) (f : ℕ → I) : Option I → Set V → Prop
  | some i, A => D.positive i A
  | none, A => {n : ℕ | D.positive (f n) A}.Infinite

def adjoin (D : RankedRequests V I) (f : ℕ → I) (hf : Function.Injective f) :
    RankedRequests V (Option I) where
  positive := newPos D f
  mono := by
    intro i A B sub pos
    cases i with
    | some j => exact D.mono j sub pos
    | none =>
      change {n : ℕ | D.positive (f n) A}.Infinite at pos
      change {n : ℕ | D.positive (f n) B}.Infinite
      exact pos.mono (fun n hn => D.mono (f n) sub hn)
  union := by
    intro i A B
    cases i with
    | some j => exact D.union j A B
    | none =>
      have eq : {n : ℕ | D.positive (f n) (A ∪ B)} =
          {n : ℕ | D.positive (f n) A} ∪ {n : ℕ | D.positive (f n) B} := by
        ext n
        exact D.union (f n) A B
      change {n : ℕ | D.positive (f n) (A ∪ B)}.Infinite ↔ _
      rw [eq]
      exact Set.infinite_union
  infinite := by
    intro i A h
    cases i with
    | some j => exact D.infinite j A h
    | none =>
      change {n : ℕ | D.positive (f n) A}.Infinite at h
      obtain ⟨n, hn⟩ := h.nonempty
      exact D.infinite (f n) A hn
  leaf := fun i => i.elim False D.leaf
  region := fun i => i.elim ∅ D.region
  child := fun i n => some (i.elim (f n) (fun j => D.child j n))
  injective_child := by
    intro i branch n m eq
    cases i with
    | none => exact hf (Option.some.inj eq)
    | some j => exact D.injective_child j branch (Option.some.inj eq)
  terminal := by
    intro i leaf A
    cases i with
    | none => exact False.elim leaf
    | some j => exact D.terminal j leaf A
  branch := by
    intro i internal A
    cases i with
    | none => exact Iff.rfl
    | some j => exact D.branch j internal A
  below := adjoinedRel D.below
  wf := over_wf _ D.wf
  descends := by
    intro i branch n
    cases i with
    | none => exact True.intro
    | some j => exact D.descends j branch n

theorem independent_positive_infinitely_often (D : RankedRequests V I) (f : ℕ → I)
    (hf : Function.Injective f) (G : SimpleGraph V) (hr : ¬ HasRay G)
    (live : {n : ℕ | D.positive (f n) Set.univ}.Infinite) :
    ∃ A : Set V, G.IsIndepSet A ∧ {n : ℕ | D.positive (f n) A}.Infinite :=
  (adjoin D f hf).independent_positive G hr none live

end OrdinalRay.RankedRequests

#print axioms OrdinalRay.RankedRequests.adjoin
#print axioms OrdinalRay.RankedRequests.independent_positive_infinitely_often
