prelude
import SingularMappingDiagonal

/-! Restriction to disjoint rows and transport back to the original set mapping. -/

namespace OrdinalRay

universe u v w t j

/-- Restrict one entry of an enumerated set map to the image of an injection. -/
noncomputable def restrictEntry {V : Type u} {W : Type v} (e : W → V) (a : Option V) :
    Option W :=
  @dite (Option W) (∃ y, a = some (e y)) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

theorem restrictEntry_eq_some_iff {V : Type u} {W : Type v} (e : W → V)
    (inj : ∀ x y, e x = e y → x = y) (a : Option V) (y : W) :
    restrictEntry e a = some y ↔ a = some (e y) := by
  refine ⟨?_, ?_⟩
  · intro h
    cases Classical.em (∃ z, a = some (e z)) with
    | inl found =>
      have eq : Classical.choose found = y := by
        unfold restrictEntry at h
        rw [dif_pos found] at h
        exact Option.some.inj h
      exact eq ▸ Classical.choose_spec found
    | inr none =>
      unfold restrictEntry at h
      rw [dif_neg none] at h
      cases h
  · intro h
    have found : ∃ z, a = some (e z) := ⟨y,h⟩
    unfold restrictEntry
    rw [dif_pos found]
    exact congrArg some (inj _ _ (Option.some.inj ((Classical.choose_spec found).symm.trans h)))

/-- Put the retained full rows back into the ambient vertex set. It suffices
that the initial rows are disjoint and internally free and that edges from
earlier rows cannot hit later rows. Edges to vertices outside the rows can be arbitrary. -/
theorem free_union_of_indexed_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w} {V : Type t}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (put : Sigma R → V) (inj : ∀ x y, put x = put y → x = y)
    (out : V → J → Option V)
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out (put ⟨i,x⟩) n ≠ some (put ⟨i,y⟩))
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n,
      out (put ⟨i,x⟩) n ≠ some (put ⟨j,y⟩)) :
    ∃ keep : Sigma R → V, (∀ a b, keep a = keep b → a = b) ∧
      ∀ a b, a ≠ b → ∀ n, out (keep a) n ≠ some (keep b) := by
  let restricted (i : I) (x : R i) (n : J) := restrictEntry put (out (put ⟨i,x⟩) n)
  have sameRow (i : I) (x y : R i) (ne : x ≠ y) (n : J) :
      restricted i x n ≠ some ⟨i,y⟩ :=
    fun h => within i x y ne n ((restrictEntry_eq_some_iff put inj _ _).mp h)
  have later (i j : I) (h : before i j) (x : R i) (y : R j) (n : J) :
      restricted i x n ≠ some ⟨j,y⟩ :=
    fun e => forward i j h x y n ((restrictEntry_eq_some_iff put inj _ _).mp e)
  cases diagonal_indexed_free_rows before wf trich r asymm base bound top thin restricted sameRow later with
  | intro retain data =>
    let g (p : Sigma R) : Sigma R := ⟨p.fst, retain p.fst p.snd⟩
    have one (a b : Sigma R) (eq : g a = g b) : a = b := by
      cases a with | mk i x =>
        cases b with | mk j y =>
          have ij : i = j := congrArg Sigma.fst eq
          cases ij
          have inner : retain i x = retain i y := eq_of_heq (Sigma.mk.inj eq).right
          exact congrArg (Sigma.mk i) (data.left i x y inner)
    refine ⟨fun a => put (g a), fun a b h => one a b (inj _ _ h), ?_⟩
    intro a b ne n h
    cases a with | mk i x =>
      cases b with | mk j y =>
        exact data.right i j x y ne n ((restrictEntry_eq_some_iff put inj _ _).mpr h)

/-- The natural-number indexing specialization. -/
theorem free_union_of_disjoint_rows {I : Type u} {Z : Type v} {R : I → Type w} {V : Type t}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (put : Sigma R → V) (inj : ∀ x y, put x = put y → x = y)
    (out : V → Nat → Option V)
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out (put ⟨i,x⟩) n ≠ some (put ⟨i,y⟩))
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n,
      out (put ⟨i,x⟩) n ≠ some (put ⟨j,y⟩)) :
    ∃ keep : Sigma R → V, (∀ a b, keep a = keep b → a = b) ∧
      ∀ a b, a ≠ b → ∀ n, out (keep a) n ≠ some (keep b) :=
  free_union_of_indexed_rows before wf trich r asymm base bound top thin put inj out within forward

end OrdinalRay

#print axioms OrdinalRay.restrictEntry_eq_some_iff
#print axioms OrdinalRay.free_union_of_indexed_rows
#print axioms OrdinalRay.free_union_of_disjoint_rows
