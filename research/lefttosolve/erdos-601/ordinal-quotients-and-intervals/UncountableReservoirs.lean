import Mathlib

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- A transfinite independent schedule with countable initial segments can
meet an uncountable reservoir at every step of a locally countable graph. -/
theorem independent_schedule_countable_neighborhoods {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (initial : ∀ i : I, (Set.Iio i).Countable) (G : SimpleGraph V)
    (degree : ∀ x, (G.neighborSet x).Countable) (B : I → Set V)
    (large : ∀ i, ¬ (B i).Countable) :
    ∃ f : I → V, (∀ i, f i ∈ B i) ∧ Function.Injective f ∧
      ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  have available (i : I) (prev : ∀ j, j < i → V) :
      ∃ x ∈ B i, ∀ j (h : j < i), x ≠ prev j h ∧ ¬ G.Adj (prev j h) x := by
    let _ : Countable (Set.Iio i) := initial i
    let forbidden (j : Set.Iio i) := insert (prev j.val j.property) (G.neighborSet (prev j.val j.property))
    have small : (⋃ j, forbidden j).Countable := Set.countable_iUnion (fun j => (degree _).insert _)
    have notsub : ¬ B i ⊆ ⋃ j, forbidden j := fun sub => large i (small.mono sub)
    obtain ⟨x, hx, outside⟩ := Set.not_subset.mp notsub
    refine ⟨x, hx, fun j h => ?_⟩
    have avoid : x ∉ forbidden ⟨j,h⟩ := fun mem => outside (Set.mem_iUnion.mpr ⟨⟨j,h⟩, mem⟩)
    exact ⟨fun eq => avoid (Or.inl eq), fun edge => avoid (Or.inr edge)⟩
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

/-- The order on the first uncountable ordinal supplies a schedule for
an arbitrary family of at most aleph-one uncountable sets. -/
theorem independent_transversal_aleph_one {T V : Type} [Nonempty T] (bound : #T ≤ ℵ₁)
    (G : SimpleGraph V) (degree : ∀ x, (G.neighborSet x).Countable)
    (B : T → Set V) (large : ∀ i, ¬ (B i).Countable) :
    ∃ f : T → V, (∀ t, f t ∈ B t) ∧ Function.Injective f ∧
      ∀ s t, s ≠ t → ¬ G.Adj (f s) (f t) := by
  classical
  let K := (ℵ₁ : Cardinal.{0}).ord.ToType
  have mkK : #K = ℵ₁ := by simp [K]
  have initial (i : K) : (Set.Iio i).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    exact (Cardinal.mk_Iio_lt i (by simp [K])).trans_eq mkK
  obtain ⟨e⟩ := (Cardinal.le_def T K).mp (bound.trans_eq mkK.symm)
  let slot : K → T := Function.invFun e
  have back : ∀ t, slot (e t) = t := Function.leftInverse_invFun e.injective
  obtain ⟨g, mem, inj, free⟩ := independent_schedule_countable_neighborhoods initial G degree
    (fun i => B (slot i)) (fun i => large (slot i))
  refine ⟨fun t => g (e t), fun t => by simpa only [back] using mem (e t), inj.comp e.injective, ?_⟩
  intro s t ne
  rcases lt_or_gt_of_ne (e.injective.ne ne) with lt | gt
  · exact free _ _ lt
  · exact fun edge => free _ _ gt edge.symm

/-- At most aleph-one uncountable reservoirs can all be met in
aleph-one or more vertices of the same independent set. -/
theorem simultaneous_uncountable_reservoirs {J V : Type} [Nonempty J] (width : #J ≤ ℵ₁)
    (G : SimpleGraph V) (degree : ∀ x, (G.neighborSet x).Countable)
    (B : J → Set V) (large : ∀ i, ¬ (B i).Countable) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, ℵ₁ ≤ #(S ∩ B i : Set V) := by
  classical
  let K := (ℵ₁ : Cardinal.{0}).ord.ToType
  have mkK : #K = ℵ₁ := by simp [K]
  have kpos : 0 < #K := mkK ▸ (Cardinal.aleph_pos 1)
  let _ : Nonempty K := Cardinal.mk_ne_zero_iff.mp kpos.ne'
  have size : #(J × K) ≤ ℵ₁ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, mkK]
    calc
      #J * ℵ₁ ≤ ℵ₁ * ℵ₁ := by gcongr
      _ = ℵ₁ := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨f, mem, inj, free⟩ := independent_transversal_aleph_one size G degree
    (fun x : J × K => B x.1) (fun x => large x.1)
  refine ⟨Set.range f, (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact free i j (fun eq => ne (congrArg f eq))
  · intro i
    let g (k : K) : (Set.range f ∩ B i : Set V) := ⟨f (i,k), ⟨⟨_,rfl⟩, mem (i,k)⟩⟩
    have gi : Function.Injective g := fun _ _ eq => congrArg Prod.snd (inj (congrArg Subtype.val eq))
    exact mkK ▸ Cardinal.mk_le_of_injective gi

end OrdinalRay

#print axioms OrdinalRay.independent_schedule_countable_neighborhoods
#print axioms OrdinalRay.independent_transversal_aleph_one
#print axioms OrdinalRay.simultaneous_uncountable_reservoirs
