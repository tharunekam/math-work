import Init

/-! A reverse unit propagation certificate over finite propositional clauses.
Each inference is checked by ordinary reduction in Lean's kernel. -/

namespace W402.UnitResolution

structure Literal where
  variableId : Nat
  positive : Bool
  deriving DecidableEq, Repr

def Literal.opposite (l : Literal) : Literal := ⟨l.variableId, !l.positive⟩

def Literal.TrueAt (l : Literal) (value : Nat → Bool) : Prop :=
  value l.variableId = l.positive

theorem Literal.opposite_true_iff (l : Literal) (value : Nat → Bool) :
    l.opposite.TrueAt value ↔ ¬l.TrueAt value := by
  rcases l with ⟨n, b⟩
  cases b <;> cases h : value n <;> simp [opposite, TrueAt, h]

abbrev Clause := List Literal

def Satisfied (value : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, l.TrueAt value

def residual (known : List Literal) (c : Clause) : Clause :=
  c.filter (fun l => decide (l.opposite ∉ known))

theorem residual_satisfied {value : Nat → Bool} {known : List Literal} {c : Clause}
    (facts : ∀ l ∈ known, l.TrueAt value) (holds : Satisfied value c) :
    Satisfied value (residual known c) := by
  obtain ⟨l, member, truth⟩ := holds
  refine ⟨l, List.mem_filter.mpr ⟨member, decide_eq_true ?_⟩, truth⟩
  intro opposite
  exact (l.opposite_true_iff value).mp (facts _ opposite) truth

def conflict (known : List Literal) : List Clause → Bool
  | [] => false
  | c :: tail =>
      match residual known c with
      | [] => true
      | [l] => conflict (l :: known) tail
      | _ :: _ :: _ => false

theorem conflict_sound {value : Nat → Bool} (hints : List Clause) (known : List Literal)
    (facts : ∀ l ∈ known, l.TrueAt value) (holds : ∀ c ∈ hints, Satisfied value c)
    (checked : conflict known hints = true) : False := by
  induction hints generalizing known with
  | nil => contradiction
  | cons clause tail ih =>
    obtain ⟨l, member, truth⟩ := residual_satisfied facts (holds clause List.mem_cons_self)
    cases found : residual known clause with
    | nil =>
      rw [found] at member
      exact List.not_mem_nil member
    | cons unit remaining =>
      cases remaining with
      | nil =>
        rw [found, List.mem_singleton] at member
        subst l
        apply ih (unit :: known)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | old
          · exact truth
          · exact facts x old
        · intro c hc
          exact holds c (List.mem_cons_of_mem clause hc)
        · simpa only [conflict, found] using checked
      | cons second rest =>
        simp only [conflict, found, Bool.false_eq_true] at checked

def inference (c : Clause) (hints : List Clause) : Bool :=
  conflict (c.map Literal.opposite) hints

theorem inference_sound (value : Nat → Bool) (c : Clause) (hints : List Clause)
    (holds : ∀ d ∈ hints, Satisfied value d) (checked : inference c hints = true) :
    Satisfied value c := by
  apply Classical.byContradiction
  intro failed
  apply conflict_sound hints (c.map Literal.opposite) _ holds checked
  intro x hx
  obtain ⟨l, member, rfl⟩ := List.mem_map.mp hx
  exact (l.opposite_true_iff value).mpr (fun truth => failed ⟨l, member, truth⟩)

def validStep (clauses : Nat → Clause) (parents : Nat → List Nat) (i : Nat) : Bool :=
  (parents i).all (fun j => decide (j < i)) &&
  inference (clauses i) ((parents i).map clauses)

theorem database_sound (value : Nat → Bool) (clauses : Nat → Clause)
    (parents : Nat → List Nat) (base last : Nat)
    (inputs : ∀ i, i < base → Satisfied value (clauses i))
    (certified : ∀ i, base ≤ i → i ≤ last → validStep clauses parents i = true)
    (empty : clauses last = []) : False := by
  have holds (i : Nat) (used : i ≤ last) : Satisfied value (clauses i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases original : i < base
      · exact inputs i original
      · obtain ⟨earlier, step⟩ := Bool.and_eq_true_iff.mp (certified i (by omega) used)
        apply inference_sound value _ _ _ step
        intro c member
        obtain ⟨j, h, rfl⟩ := List.mem_map.mp member
        have less := of_decide_eq_true ((List.all_eq_true.mp earlier) j h)
        exact ih j less (by omega)
  obtain ⟨l, hl, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at hl
  exact List.not_mem_nil hl

end W402.UnitResolution

#print axioms W402.UnitResolution.inference_sound
#print axioms W402.UnitResolution.database_sound
