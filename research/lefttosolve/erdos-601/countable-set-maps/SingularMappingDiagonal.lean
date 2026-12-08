prelude
import SingularMappingBounds

/-! Simultaneous choice of a full subrow at singular cardinality.
This is the diagonal row argument in Hajnal's free-set theorem (1961).
The regular-cardinal pigeonhole and splitting inputs are stated explicitly. -/

namespace OrdinalRay

universe u v w j

/-- Divide each row into many full subrows so all its outgoing edges into
previous rows have column index strictly below one cutoff for the new row. -/
theorem separate_indexed_previous_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → J → Option (Sigma R)) :
    ∃ rows : ∀ i, HajnalColumns Z (R i), ∀ i j, before j i →
      ∀ z x t y n, out i ((rows i).put z x) n = some ⟨j, (rows j).put t y⟩ →
        r t (rows i).cutoff := by
  let Good (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j))
      (C : HajnalColumns Z (R i)) :=
    ∀ j (h : before j i) z x t y n,
      out i (C.put z x) n = some ⟨j, (prev j h).put t y⟩ → r t C.cutoff
  have next (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j)) :
      ∃ C : HajnalColumns Z (R i), Good i prev C := by
    let reach (x : R i) := bound_indexed_hits_in_previous_rows r base bound before i prev (out i x)
    let rank (x : R i) := Classical.choose (reach x)
    cases thin i rank with
    | intro C same =>
      refine ⟨C, ?_⟩
      intro j h z x t y n edge
      have e : r t (rank (C.put z x)) := Classical.choose_spec (reach (C.put z x)) n j h t y edge
      exact same z x ▸ e
  let pick (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j)) :=
    Classical.choose (next i prev)
  let rows : ∀ i, HajnalColumns Z (R i) := wf.fix pick
  have unfold_row (i : I) : rows i = pick i (fun j _ => rows j) := WellFounded.fix_eq _ _ _
  refine ⟨rows, ?_⟩
  intro i j h z x t y n edge
  have e : out i ((pick i (fun j _ => rows j)).put z x) n = some ⟨j, (rows j).put t y⟩ :=
    unfold_row i ▸ edge
  have b := Classical.choose_spec (next i (fun j _ => rows j)) j h z x t y n e
  exact (unfold_row i).symm ▸ b

/-- The natural-number indexing specialization. -/
theorem separate_previous_rows {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → Nat → Option (Sigma R)) :
    ∃ rows : ∀ i, HajnalColumns Z (R i), ∀ i j, before j i →
      ∀ z x t y n, out i ((rows i).put z x) n = some ⟨j, (rows j).put t y⟩ →
        r t (rows i).cutoff :=
  separate_indexed_previous_rows before wf r base bound thin out

/-- Select one common column in every row. Within-row freedom and absence of
forward edges are preserved, and the diagonal cutoff excludes every backward
edge. The resulting selection retains an injection from every entire row. -/
theorem diagonal_indexed_free_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → J → Option (Sigma R))
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out i x n ≠ some ⟨i, y⟩)
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n, out i x n ≠ some ⟨j, y⟩) :
    ∃ retain : ∀ i, R i → R i,
      (∀ i x y, retain i x = retain i y → x = y) ∧
      ∀ i j (x : R i) (y : R j), (⟨i,x⟩ : Sigma R) ≠ ⟨j,y⟩ →
        ∀ n, out i (retain i x) n ≠ some ⟨j, retain j y⟩ := by
  cases separate_indexed_previous_rows before wf r base bound thin out with
  | intro rows sep =>
    cases top (fun i => (rows i).cutoff) with
    | intro z high =>
      let keep (i : I) (x : R i) := (rows i).put z x
      have inj (i : I) (x y : R i) (e : keep i x = keep i y) : x = y :=
        ((rows i).inj z z x y e).right
      refine ⟨keep, inj, ?_⟩
      intro i j x y ne n e
      cases trich i j with
      | inl fw => exact forward i j fw (keep i x) (keep j y) n e
      | inr rest =>
        cases rest with
        | inl eq =>
          cases eq
          have diff : keep i x ≠ keep i y := fun h => ne (congrArg (Sigma.mk i) (inj i x y h))
          exact within i _ _ diff n e
        | inr back =>
          exact asymm _ _ (high i) (sep i j back z x z y n e)

/-- The natural-number indexing specialization. -/
theorem diagonal_free_rows {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → Nat → Option (Sigma R))
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out i x n ≠ some ⟨i, y⟩)
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n, out i x n ≠ some ⟨j, y⟩) :
    ∃ retain : ∀ i, R i → R i,
      (∀ i x y, retain i x = retain i y → x = y) ∧
      ∀ i j (x : R i) (y : R j), (⟨i,x⟩ : Sigma R) ≠ ⟨j,y⟩ →
        ∀ n, out i (retain i x) n ≠ some ⟨j, retain j y⟩ :=
  diagonal_indexed_free_rows before wf trich r asymm base bound top thin out within forward

end OrdinalRay

#print axioms OrdinalRay.separate_indexed_previous_rows
#print axioms OrdinalRay.separate_previous_rows
#print axioms OrdinalRay.diagonal_indexed_free_rows
#print axioms OrdinalRay.diagonal_free_rows
