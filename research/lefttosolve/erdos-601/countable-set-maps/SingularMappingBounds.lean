prelude
import Init.Classical
import Init.WF

/-! Countable-hit bounds for the singular step of Hajnal's free-set theorem.
The index of a column hit by an outgoing list entry is unique because all
previously divided rows have disjoint columns. -/

namespace OrdinalRay

universe u v w j

/-- A countable sequence of uniquely labeled hits is bounded in any order in
which every countable sequence is strictly bounded. -/
theorem bound_indexed_labels {J : Type j} {Z : Type u} (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c) (hits : J → Z → Prop)
    (unique : ∀ n z t, hits n z → hits n t → z = t) :
    ∃ c, ∀ n z, hits n z → r z c := by
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  let label (n : J) := if h : ∃ z, hits n z then Classical.choose h else base
  cases bound label with
  | intro c upper =>
    refine ⟨c, ?_⟩
    intro n z h
    have has : ∃ t, hits n t := ⟨z, h⟩
    have picked : label n = z := by
      dsimp only [label]
      rw [dif_pos has]
      exact unique n _ z (Classical.choose_spec has) h
    exact picked ▸ upper n

/-- The natural-number indexing specialization. -/
theorem bound_countably_many_labels {Z : Type u} (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c) (hits : Nat → Z → Prop)
    (unique : ∀ n z t, hits n z → hits n t → z = t) :
    ∃ c, ∀ n z, hits n z → r z c :=
  bound_indexed_labels r base bound hits unique

/-- A column decomposition of one row with a remembered cutoff. -/
structure HajnalColumns (Z : Type u) (X : Type v) where
  cutoff : Z
  put : Z → X → X
  inj : ∀ a b x y, put a x = put b y → a = b ∧ x = y

/-- Two descriptions of the same point in previously divided rows name the same column. -/
theorem previous_hit_label_unique {I : Type u} {Z : Type v} {R : I → Type w}
    {before : I → I → Prop} {i : I}
    (prev : ∀ j, before j i → HajnalColumns Z (R j))
    {j k : I} (hj : before j i) (hk : before k i) {a b : Z} {x : R j} {y : R k}
    (eq : (⟨j, (prev j hj).put a x⟩ : Sigma R) = ⟨k, (prev k hk).put b y⟩) : a = b := by
  have same : j = k := congrArg Sigma.fst eq
  cases same
  have inner : (prev j hj).put a x = (prev j hj).put b y := by
    cases Sigma.mk.inj eq with
    | intro _ h => exact eq_of_heq h
  exact ((prev j hj).inj a b x y inner).left

/-- All earlier columns reached by an enumerated outgoing row map at one vertex
lie below a single cutoff, even when the previous rows have different types. -/
theorem bound_indexed_hits_in_previous_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w}
    (r : Z → Z → Prop) (base : Z) (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (before : I → I → Prop) (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j))
    (out : J → Option (Sigma R)) :
    ∃ c, ∀ n j (h : before j i) z y,
      out n = some ⟨j, (prev j h).put z y⟩ → r z c := by
  let hits (n : J) (z : Z) :=
    ∃ j, ∃ h : before j i, ∃ y, out n = some ⟨j, (prev j h).put z y⟩
  have uniq (n : J) (a b : Z) (ha : hits n a) (hb : hits n b) : a = b := by
    cases ha with | intro j aj =>
      cases aj with | intro hj ay =>
        cases ay with | intro x ex =>
          cases hb with | intro k bk =>
            cases bk with | intro hk by' =>
              cases by' with | intro y ey =>
                exact previous_hit_label_unique prev hj hk (Option.some.inj (ex.symm.trans ey))
  cases bound_indexed_labels r base bound hits uniq with
  | intro c hc =>
    exact ⟨c, fun n j h z y e => hc n z ⟨j, h, y, e⟩⟩

/-- The natural-number indexing specialization. -/
theorem bound_hits_in_previous_rows {I : Type u} {Z : Type v} {R : I → Type w}
    (r : Z → Z → Prop) (base : Z) (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (before : I → I → Prop) (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j))
    (out : Nat → Option (Sigma R)) :
    ∃ c, ∀ n j (h : before j i) z y,
      out n = some ⟨j, (prev j h).put z y⟩ → r z c :=
  bound_indexed_hits_in_previous_rows r base bound before i prev out

end OrdinalRay

#print axioms OrdinalRay.bound_indexed_labels
#print axioms OrdinalRay.bound_countably_many_labels
#print axioms OrdinalRay.previous_hit_label_unique
#print axioms OrdinalRay.bound_indexed_hits_in_previous_rows
#print axioms OrdinalRay.bound_hits_in_previous_rows
