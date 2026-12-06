import BoundedRingPlacement
import ShortRow

namespace W402.ShortCycleBound

open SimpleGraph

/-- The statement discharged by the labelled rows of one positive-edge certificate. -/
def Excludes (order which : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (xs : List V),
    Fintype.card V = order → (∀ v, 2 ≤ G.degree v) →
    (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    Placement G a b xs order (boundedRingEdges order which) →
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G

theorem exclude_of_rows {order which count root : ℕ} (db : ℕ → SearchRow)
    (rootBound : root < count) (rootOrder : (db root).order = order)
    (rootEdges : (db root).edges = boundedRingEdges order which)
    (checked : ∀ i : Fin count, shortRowValid db order i = true) : Excludes order which := by
  intro V _ G _ a b xs card floor ordinary place
  by_contra none
  have noFour : ¬ cycleGraph 4 ⊑ G := fun h => none (Or.inl h)
  have noEight : ¬ cycleGraph 8 ⊑ G := fun h => none (Or.inr h)
  apply short_row_sound G floor ordinary card.le db count checked noFour noEight root rootBound xs
  simpa only [rootOrder, rootEdges] using place

theorem shorten_through_eighteen
    (tables : ∀ n, 16 ≤ n → n ≤ 18 → ∀ d, 1 ≤ d → d ≤ 10 →
      (d = 9 → 17 ≤ n) → (d = 10 → 18 ≤ n) → Excludes n d)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 18) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (ring : cycleGraph 16 ⊑ G) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  have lower : 16 ≤ Fintype.card V := by
    obtain ⟨f⟩ := ring
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  obtain ⟨a,b,distinct,degrees⟩ := mark_two G M (by omega) few ordinary
  obtain ⟨d,positive,bounded,nine,ten,u,v,pair,xs,placed⟩ := place_bounded_ring G distinct cap ring
  refine tables (Fintype.card V) lower cap d positive bounded nine ten V G u v xs rfl floor ?_ placed
  intro w first second
  rcases pair with h | h
  · exact degrees w (h.1 ▸ first) (h.2 ▸ second)
  · exact degrees w (h.2 ▸ second) (h.1 ▸ first)

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.exclude_of_rows
#print axioms W402.ShortCycleBound.shorten_through_eighteen
