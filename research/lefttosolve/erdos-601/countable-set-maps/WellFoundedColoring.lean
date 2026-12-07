prelude
import Init.Classical
import Init.WF

/-! Well-founded greedy coloring with a second coordinate for ties. -/

namespace OrdinalRay

universe u v w

/-- Any directed constraint from a vertex to an earlier vertex can be solved
by avoiding that vertex's color. A second label can already separate some
constraints. No compatibility assumption on colors at unrelated vertices is needed. -/
theorem wellFounded_pair_coloring {V : Type u} {C : Type v} {D : Type w}
    (rel : V → V → Prop) (wf : WellFounded rel) (edge : V → V → Prop) (label : V → D)
    (split : ∀ x y, x ≠ y → edge x y → rel y x ∨ label x ≠ label y)
    (available : ∀ x (prev : ∀ y, rel y x → C), ∃ c : C,
      ∀ y (hy : rel y x), edge x y → c ≠ prev y hy) :
    ∃ color : V → C × D, ∀ x y, x ≠ y → edge x y → color x ≠ color y := by
  let pick (x : V) (prev : ∀ y, rel y x → C) := Classical.choose (available x prev)
  let first : V → C := wf.fix pick
  have unfold_first (x : V) : first x = pick x (fun y _ => first y) :=
    WellFounded.fix_eq _ _ _
  refine ⟨fun x => (first x, label x), ?_⟩
  intro x y xy e same
  cases split x y xy e with
  | inl h =>
    have avoid := Classical.choose_spec (available x (fun y _ => first y)) y h e
    exact avoid ((unfold_first x).symm.trans (congrArg Prod.fst same))
  | inr h => exact h (congrArg Prod.snd same)

/-- A palette escaping every J-indexed family supplies a color at each earlier-neighbor set. -/
theorem available_of_indexed_enumeration {V : Type u} {C : Type v} {J : Type w} (base : C)
    (avoid : ∀ f : J → C, ∃ c : C, ∀ n, c ≠ f n)
    (rel : V → V → Prop) (edge : V → V → Prop)
    (enumerate : ∀ x, J → Option { y : V // rel y x ∧ edge x y })
    (covers : ∀ x y (hy : rel y x) (e : edge x y), ∃ n, enumerate x n = some ⟨y, hy, e⟩) :
    ∀ x (prev : ∀ y, rel y x → C), ∃ c : C,
      ∀ y (hy : rel y x), edge x y → c ≠ prev y hy := by
  intro x prev
  let colors (n : J) : C := match enumerate x n with
    | none => base
    | some z => prev z.val z.property.left
  cases avoid colors with
  | intro c hc =>
    refine ⟨c, ?_⟩
    intro y hy e
    cases covers x y hy e with
    | intro n hn =>
      have eq : colors n = prev y hy := by
        change (match enumerate x n with | none => base | some z => prev z.val z.property.left) = _
        rw [hn]
      exact fun same => hc n (same.trans eq.symm)

/-- Countably indexed successor lists give the corresponding availability principle. -/
theorem available_of_enumeration {V : Type u} {C : Type v} (base : C)
    (avoid : ∀ f : Nat → C, ∃ c : C, ∀ n, c ≠ f n)
    (rel : V → V → Prop) (edge : V → V → Prop)
    (enumerate : ∀ x, Nat → Option { y : V // rel y x ∧ edge x y })
    (covers : ∀ x y (hy : rel y x) (e : edge x y), ∃ n, enumerate x n = some ⟨y, hy, e⟩) :
    ∀ x (prev : ∀ y, rel y x → C), ∃ c : C,
      ∀ y (hy : rel y x), edge x y → c ≠ prev y hy :=
  available_of_indexed_enumeration base avoid rel edge enumerate covers

end OrdinalRay

#print axioms OrdinalRay.wellFounded_pair_coloring
#print axioms OrdinalRay.available_of_indexed_enumeration
#print axioms OrdinalRay.available_of_enumeration
