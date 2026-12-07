import Mathlib

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- Every set of fewer than κ vertices together has fewer than κ
neighbors. This applies also when κ is singular. -/
def SmallNeighborhoodUnions {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) : Prop :=
  ∀ A : Set V, #A < κ → #(⋃ a : A, G.neighborSet a.val) < κ

/-- A uniform bound below an infinite cardinal suffices, even if the
cardinal is singular. -/
theorem smallNeighborhoodUnions_of_uniform {V : Type} {κ μ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (small : μ < κ) (G : SimpleGraph V) (bounded : ∀ v, #(G.neighborSet v) ≤ μ) :
    SmallNeighborhoodUnions κ G := by
  intro A cardA
  have upper : (⨆ a : A, #(G.neighborSet a.val)) ≤ μ := ciSup_le' (fun a => bounded a.val)
  exact (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt infinite cardA (upper.trans_lt small))

/-- At a regular infinite cardinal the usual pointwise degree condition
is enough. There need not be a uniform bound below κ. -/
theorem smallNeighborhoodUnions_of_regular {V : Type} {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (G : SimpleGraph V) (bounded : ∀ v, #(G.neighborSet v) < κ) :
    SmallNeighborhoodUnions κ G := by
  intro A cardA
  exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular reg cardA).mpr (fun a => bounded a.val)

/-- Each individual neighborhood is small in a graph preserving small
neighborhood unions. -/
theorem smallNeighborhoodUnions_degree {V : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (closed : SmallNeighborhoodUnions κ G) (v : V) : #(G.neighborSet v) < κ := by
  have cardOne : #({v} : Set V) < κ := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le infinite
  have sub : G.neighborSet v ⊆ ⋃ a : ({v} : Set V), G.neighborSet a.val := by
    intro x edge
    exact Set.mem_iUnion.mpr ⟨⟨v,rfl⟩,edge⟩
  exact (Cardinal.mk_le_mk_of_subset sub).trans_lt (closed _ cardOne)

theorem smallNeighborhoodUnions_iff_regular_degree {V : Type} {κ : Cardinal.{0}}
    (reg : κ.IsRegular) (G : SimpleGraph V) :
    SmallNeighborhoodUnions κ G ↔ ∀ x, #(G.neighborSet x) < κ :=
  ⟨smallNeighborhoodUnions_degree reg.aleph0_le G, smallNeighborhoodUnions_of_regular reg G⟩

/-- Small neighborhood unions persist on pulling back along an injection. -/
theorem smallNeighborhoodUnions_comap {V W : Type} {κ : Cardinal.{0}} (G : SimpleGraph W)
    (closed : SmallNeighborhoodUnions κ G) (f : V → W) (inj : Function.Injective f) :
    SmallNeighborhoodUnions κ (G.comap f) := by
  intro A small
  let B := f '' A
  let U := ⋃ b : B, G.neighborSet b.val
  have upper : #U < κ := closed B (Cardinal.mk_image_le.trans_lt small)
  have sub : (⋃ a : A, (G.comap f).neighborSet a.val) ⊆ f ⁻¹' U := by
    intro x hx
    obtain ⟨a, edge⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨f a.val, a.val, a.property, rfl⟩,edge⟩
  exact (Cardinal.mk_le_mk_of_subset sub).trans_lt ((Cardinal.mk_preimage_of_injective f U inj).trans_lt upper)

/-- Extending any graph supported on fewer than κ vertices by isolated
vertices gives a graph preserving small neighborhood unions. -/
theorem smallNeighborhoodUnions_map_from_small {V W : Type} {κ : Cardinal.{0}} (small : #V < κ)
    (G : SimpleGraph V) (e : V ↪ W) : SmallNeighborhoodUnions κ (G.map e) := by
  intro A _
  have sub : (⋃ a : A, (G.map e).neighborSet a.val) ⊆ Set.range e := by
    intro y hy
    obtain ⟨a,edge⟩ := Set.mem_iUnion.mp hy
    obtain ⟨_, v, _, _, eq⟩ := (SimpleGraph.map_adj e G a.val y).mp edge
    exact ⟨v,eq⟩
  exact (Cardinal.mk_le_mk_of_subset sub).trans_lt (Cardinal.mk_range_le.trans_lt small)

/-- Transfinite selection of independent representatives at arbitrary
infinite κ. At each stage both the previous vertices and their entire
neighborhood union have size strictly less than κ. -/
theorem independent_schedule_small_neighborhoods {I V : Type} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (initial : ∀ i : I, #(Set.Iio i) < κ)
    (G : SimpleGraph V) (closed : SmallNeighborhoodUnions κ G)
    (B : I → Set V) (large : ∀ i, κ ≤ #(B i)) :
    ∃ f : I → V, (∀ i, f i ∈ B i) ∧ Function.Injective f ∧
      ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  have available (i : I) (prev : ∀ j, j < i → V) :
      ∃ x ∈ B i, ∀ j (h : j < i), x ≠ prev j h ∧ ¬ G.Adj (prev j h) x := by
    let P := Set.range (fun j : Set.Iio i => prev j.val j.property)
    let U := ⋃ v : P, G.neighborSet v.val
    have smallP : #P < κ := Cardinal.mk_range_le.trans_lt (initial i)
    have smallU : #U < κ := closed P smallP
    have small : #(P ∪ U : Set V) < κ :=
      (Cardinal.mk_union_le P U).trans_lt (Cardinal.add_lt_of_lt infinite smallP smallU)
    obtain ⟨x, hx, outside⟩ := Set.not_subset.mp (show ¬ B i ⊆ P ∪ U from
      fun sub => small.not_ge ((large i).trans (Cardinal.mk_le_mk_of_subset sub)))
    refine ⟨x, hx, fun j h => ?_⟩
    have inside : prev j h ∈ P := ⟨⟨j,h⟩,rfl⟩
    exact ⟨fun eq => outside (Or.inl (eq ▸ inside)), fun edge =>
      outside (Or.inr (Set.mem_iUnion.mpr ⟨⟨prev j h,inside⟩,edge⟩))⟩
  let select (i : I) (prev : ∀ j, j < i → V) := (available i prev).choose
  let f : I → V := wellFounded_lt.fix select
  have spec (i : I) : f i ∈ B i ∧ ∀ j, j < i → f i ≠ f j ∧ ¬ G.Adj (f j) (f i) := by
    let P (x : V) := x ∈ B i ∧ ∀ j, j < i → x ≠ f j ∧ ¬ G.Adj (f j) x
    change P (f i)
    have eq : f i = select i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    exact (congrArg P eq).mpr (available i (fun j _ => f j)).choose_spec
  refine ⟨f, fun i => (spec i).1, ?_, fun i j lt => ((spec j).2 i lt).2⟩
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact (((spec j).2 i lt).1 eq.symm).elim
  · exact same
  · exact (((spec i).2 j gt).1 eq).elim

end OrdinalRay

#print axioms OrdinalRay.SmallNeighborhoodUnions
#print axioms OrdinalRay.smallNeighborhoodUnions_of_uniform
#print axioms OrdinalRay.smallNeighborhoodUnions_of_regular
#print axioms OrdinalRay.smallNeighborhoodUnions_degree
#print axioms OrdinalRay.smallNeighborhoodUnions_iff_regular_degree
#print axioms OrdinalRay.smallNeighborhoodUnions_comap
#print axioms OrdinalRay.smallNeighborhoodUnions_map_from_small
#print axioms OrdinalRay.independent_schedule_small_neighborhoods
