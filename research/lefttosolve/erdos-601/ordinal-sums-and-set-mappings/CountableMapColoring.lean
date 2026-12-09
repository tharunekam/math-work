import CountableForwardHull
import WellFoundedColoring

/-! An uncountable palette suffices to color a countable-valued set mapping. -/

namespace OrdinalRay

universe u v

/-- A directed graph on a well-order with countable out-neighborhoods has a proper
coloring by an arbitrary uncountable palette together with a natural number.
The first coordinate separates distinct forward-hull leaders. The second
coordinate distinguishes vertices in a common (countable) leader fiber. -/
theorem color_countable_set_map {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (F : V → Set V) (small : ∀ x, (F x).Countable) (C : Type v) [Uncountable C] :
    ∃ color : V → C × ℕ, ∀ x y, x ≠ y → y ∈ F x → color x ≠ color y := by
  classical
  let leader := forwardLeader F
  let rel (y x : V) := leader y < leader x
  have wf : WellFounded rel := InvImage.wf leader wellFounded_lt
  let earlier (x : V) : Set V := {y | y ∈ F x ∧ rel y x}
  have chooseColor (x : V) (prev : ∀ y, rel y x → C) :
      ∃ c : C, ∀ y (hy : y ∈ earlier x), c ≠ prev y hy.2 := by
    have small' : (earlier x).Countable := (small x).mono (fun _ hy => hy.1)
    let _ : Countable (earlier x) := small'.to_subtype
    let used (y : earlier x) := prev y.val y.property.2
    have used_small := Set.countable_range used
    have some_unused : ∃ c : C, c ∉ Set.range used := by
      by_contra! full
      apply Set.not_countable_univ (α := C)
      exact used_small.mono (fun c _ => full c)
    obtain ⟨c, hc⟩ := some_unused
    exact ⟨c, fun y hy eq => hc ⟨⟨y, hy⟩, eq.symm⟩⟩
  have index_exists (i : V) : ∃ f : V → ℕ, Set.InjOn f {x | leader x = i} :=
    Set.countable_iff_exists_injOn.mp (countable_forwardLeader_fiber F small i)
  let index (i : V) := (index_exists i).choose
  let label (x : V) := index (leader x) x
  apply wellFounded_pair_coloring rel wf (fun x y => y ∈ F x) label
  · intro x y xy edge
    obtain lt | eq := lt_or_eq_of_le (forwardLeader_le_of_step F edge)
    · exact Or.inl lt
    · right
      intro same
      change leader y = leader x at eq
      change index (leader x) x = index (leader y) y at same
      rw [eq] at same
      exact xy ((index_exists (leader x)).choose_spec rfl eq same)
  · intro x prev
    obtain ⟨c, hc⟩ := chooseColor x prev
    exact ⟨c, fun y hy e => hc y ⟨e, hy⟩⟩

end OrdinalRay

#print axioms OrdinalRay.color_countable_set_map
