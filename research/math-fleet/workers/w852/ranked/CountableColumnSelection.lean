import CountableMapFreeSet
import ProjectedSlots
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Independent selections across countably many columns of an initial ordinal. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Project every directed neighbor of every vertex at the specified level. -/
def projectedNeighbors {I K : Type} (F : I × K → Finset (I × K)) (x : K) : Set K :=
  ⋃ i : I, Prod.snd '' (↑(F (i, x)) : Set (I × K))

theorem countable_projectedNeighbors {I K : Type} [Countable I]
    (F : I × K → Finset (I × K)) (x : K) : (projectedNeighbors F x).Countable :=
  Set.countable_iUnion (fun i => (F (i, x)).finite_toSet.countable.image Prod.snd)

theorem mem_projectedNeighbors {I K : Type} (F : I × K → Finset (I × K))
    (x y : I × K) (h : y ∈ F x) : y.2 ∈ projectedNeighbors F x.2 :=
  Set.mem_iUnion.mpr ⟨x.1, y, h, rfl⟩

/-- A free projection supplies disjoint sets of levels for all countably many columns. -/
theorem independent_columns_of_free_projection (κ : Cardinal.{0}) (inf : ℵ₀ ≤ κ)
    (I : Type) (width : #I ≤ κ) (G : SimpleGraph (I × κ.ord.ToType))
    (F : I × κ.ord.ToType → Finset (I × κ.ord.ToType))
    (cover : ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y)
    (freeLevels : ∃ A : Set κ.ord.ToType, κ ≤ #A ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ projectedNeighbors F x) :
    ∃ f : I → κ.ord.ToType → κ.ord.ToType,
      (∀ i, Function.Injective (f i)) ∧
      ∀ x y : I × κ.ord.ToType, x ≠ y → ¬ G.Adj (x.1, f x.1 x.2) (y.1, f y.1 y.2) := by
  classical
  let K := κ.ord.ToType
  have cardK : #K = κ := by simp [K]
  obtain ⟨A, size, apart⟩ := freeLevels
  obtain ⟨embed⟩ := (Cardinal.le_def K A).mp (cardK.le.trans size)
  let level (a : K) : K := (embed a).val
  have linj : Function.Injective level := fun _ _ h => embed.injective (Subtype.ext h)
  have free (a b : K) (ne : a ≠ b) : level b ∉ projectedNeighbors F (level a) :=
    apart _ (embed a).property _ (embed b).property (fun e => ne (linj e))
  have fit : #(I × K) ≤ #K := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id, cardK]
    exact Cardinal.mul_le_of_le inf width le_rfl
  obtain ⟨slot⟩ := (Cardinal.le_def (I × K) K).mp fit
  let f (i : I) (x : K) := level (slot (i, x))
  refine ⟨f, ?_, ?_⟩
  · intro i x y eq
    exact row_injective_of_slots level (fun _ _ h => linj h) slot (fun _ _ h => slot.injective h)
      i x y eq
  · exact independent_of_projected_slots G.Adj (fun x y => y ∈ F x)
      (fun x y => y ∈ projectedNeighbors F x) cover (mem_projectedNeighbors F) level free
      slot (fun _ _ h => slot.injective h)

/-- For a graph with a finite-valued orientation on countably many columns, select
an injective full-size family in each column, simultaneously independent across all columns. -/
theorem countable_independent_columns (κ : Cardinal.{0}) (cof : ℵ₁ < κ.ord.cof)
    (I : Type) [Countable I] (G : SimpleGraph (I × κ.ord.ToType))
    (F : I × κ.ord.ToType → Finset (I × κ.ord.ToType))
    (cover : ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y) :
    ∃ f : I → κ.ord.ToType → κ.ord.ToType,
      (∀ i, Function.Injective (f i)) ∧
      ∀ x y : I × κ.ord.ToType, x ≠ y → ¬ G.Adj (x.1, f x.1 x.2) (y.1, f y.1 y.2) := by
  have inf : ℵ₀ ≤ κ := Cardinal.aleph0_lt_aleph_one.le.trans (cof.le.trans (Cardinal.cof_ord_le κ))
  apply independent_columns_of_free_projection κ inf I (Cardinal.mk_le_aleph0.trans inf) G F cover
  exact free_set_of_countable_map κ (by simp) cof (projectedNeighbors F) (countable_projectedNeighbors F)

end OrdinalRay

#print axioms OrdinalRay.countable_projectedNeighbors
#print axioms OrdinalRay.mem_projectedNeighbors
#print axioms OrdinalRay.countable_independent_columns

#print axioms OrdinalRay.independent_columns_of_free_projection
