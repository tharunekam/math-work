import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
Finite-set bounds used when propagating the degree constraints of a partial
simple graph. Vertices outside the diagram have an explicit cardinality bound.
-/

namespace W402.DegreeDomains

variable {V : Type*} [DecidableEq V]

/-- A vertex with no slack in its possible neighbors needs every named option.
Overlap between admitted and exterior options is allowed. -/
theorem tight_neighbors (actual admitted exterior : Finset V) (quota room : Nat)
    (cover : actual ⊆ admitted ∪ exterior) (outside : exterior.card ≤ room)
    (lower : quota ≤ actual.card) (tight : admitted.card + room ≤ quota) :
    admitted ⊆ actual ∧ actual.card = quota := by
  have upper : (admitted ∪ exterior).card ≤ quota :=
    (Finset.card_union_le admitted exterior).trans
      ((Nat.add_le_add_left outside admitted.card).trans tight)
  have eq : actual = admitted ∪ exterior :=
    Finset.eq_of_subset_of_card_le cover (upper.trans lower)
  refine ⟨?_, Nat.le_antisymm ((Finset.card_le_card cover).trans upper) lower⟩
  intro v hv
  rw [eq]
  exact Finset.mem_union_left exterior hv

/-- The global cap bounds the unnamed vertices. -/
theorem exterior_capacity [Fintype V] (named : Finset V) (capacity : Nat)
    (bounded : Fintype.card V ≤ capacity) :
    (Finset.univ \ named).card ≤ capacity - named.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ named), Finset.card_univ]
  exact Nat.sub_le_sub_right bounded named.card

/-- Every vertex forced to have degree at most two consumes an old exception. -/
theorem forced_subset (degree : V → Nat) (marked forced : Finset V)
    (ordinary : ∀ v ∉ marked, 3 ≤ degree v)
    (low : ∀ v ∈ forced, degree v ≤ 2) : forced ⊆ marked := by
  intro v hv
  by_contra outside
  have lower := ordinary v outside
  have upper := low v hv
  omega

theorem two_forced (degree : V → Nat) (marked forced : Finset V)
    (small : marked.card ≤ 2) (full : forced.card = 2)
    (ordinary : ∀ v ∉ marked, 3 ≤ degree v)
    (low : ∀ v ∈ forced, degree v ≤ 2) : ∀ v ∉ forced, 3 ≤ degree v := by
  have eq : forced = marked := Finset.eq_of_subset_of_card_le
    (forced_subset degree marked forced ordinary low) (by omega)
  simpa only [eq] using ordinary

end W402.DegreeDomains

#print axioms W402.DegreeDomains.tight_neighbors
#print axioms W402.DegreeDomains.exterior_capacity
#print axioms W402.DegreeDomains.forced_subset
#print axioms W402.DegreeDomains.two_forced
