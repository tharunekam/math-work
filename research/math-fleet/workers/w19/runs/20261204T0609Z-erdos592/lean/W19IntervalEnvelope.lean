import W19SmallRamsey
import Mathlib.Order.Interval.Finset.Nat

/-! Adding all non-nested pairs to a graph on vertices with finite
natural-coordinate intervals preserves nested-pair payoffs and destroys
every infinite independent set. On an infinite carrier it therefore cannot
be triangle-free. This isolates a limit of a proposed game argument; it
is not a counterexample to an ordinal partition relation. -/
namespace W19IntervalEnvelope
universe u
variable {V : Type u}

def Nested (l r : V → Nat) (x y : V) : Prop :=
  (l x < l y ∧ r y < r x) ∨ (l y < l x ∧ r x < r y)

theorem nested_symm {l r : V → Nat} {x y : V} : Nested l r x y ↔ Nested l r y x :=
  or_comm

def envelope (g : SimpleGraph V) (l r : V → Nat) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (¬ Nested l r x y ∨ g.Adj x y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun hn hk => hn (nested_symm.mpr hk)) (fun hg => hg.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem retains_nested (g : SimpleGraph V) {l r : V → Nat} {x y : V} (hn : Nested l r x y) :
    (envelope g l r).Adj x y ↔ g.Adj x y := by
  exact ⟨fun h => h.2.resolve_left (not_not.mpr hn), fun h => ⟨h.ne,Or.inr h⟩⟩

theorem finite_independent (g : SimpleGraph V) {l r : V → Nat} (valid : ∀ v, l v ≤ r v)
    {s : Set V} (ind : (envelope g l r).IsIndepSet s) : s.Finite := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have nest {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hn : a ≠ b) : Nested l r a b := by
    by_contra hf
    exact ind ha hb hn ⟨hn,Or.inl hf⟩
  have toBound : Set.MapsTo l s (Set.Iic (r x)) := by
    intro y hy
    change l y ≤ r x
    by_cases eq : y = x
    · simpa only [eq] using valid x
    · rcases nest hy hx eq with h | h
      · exact (le_of_lt h.1).trans (valid x)
      · exact (valid y).trans (le_of_lt h.2)
  have inj : Set.InjOn l s := by
    intro a ha b hb eq
    by_contra hne
    rcases nest ha hb hne with h | h
    · exact (ne_of_lt h.1) eq
    · exact (ne_of_lt h.1) eq.symm
  exact Set.Finite.of_injOn toBound inj (Set.finite_Iic _)

theorem not_triangleFree [Infinite V] (g : SimpleGraph V) {l r : V → Nat}
    (valid : ∀ v, l v ≤ r v) : ¬(envelope g l r).CliqueFree 3 := by
  intro h
  obtain ⟨s, hs, hi⟩ := W19SmallRamsey.infinite_independent_of_triangleFree _ h
  exact hs (finite_independent g valid hi)

end W19IntervalEnvelope
