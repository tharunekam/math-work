import ProjectionSweepCoordinates
import Mathlib.Data.Finset.Sort

namespace Erdos132.ProjectionSweepOrder

open Finset Erdos132.ProjectionSweepCoordinates
open scoped Classical

/-- Within an open chamber no two sites have the same projected height. -/
theorem separate_in_chamber {α : Type*} (A : Finset α) (U V : α → ℚ)
    (injective : Set.InjOn U (A : Set α)) {l : ℚ} (regular : l∉eventTimes A U V) :
    Set.InjOn (height U V l) (A : Set α) := by
  intro x hx y hy eq
  by_contra distinct
  have du : U x≠U y := fun h => distinct (injective hx hy h)
  have hit := (time_eq_iff du l).mpr eq
  exact regular (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,distinct⟩,hit⟩)

/-- A finite set with distinct rational labels has a bijective order of its
sites through all ranks from zero to its cardinality minus one. -/
theorem exists_rank_order {α : Type*} (A : Finset α) (h : α → ℚ)
    (injective : Set.InjOn h (A : Set α)) :
    ∃ P : Fin A.card ≃ ↥A, StrictMono (fun i => h (P i).val) := by
  classical
  let B := A.image h
  let f : ↥A → ↥B := fun x => ⟨h x.val,mem_image_of_mem _ x.property⟩
  have bijective : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (injective x.property y.property (congrArg Subtype.val eq))
    · intro v
      obtain ⟨x,hx,hit⟩ := mem_image.mp v.property
      exact ⟨⟨x,hx⟩,Subtype.ext hit⟩
  let e := Equiv.ofBijective f bijective
  let iso := B.orderIsoOfFin (show B.card=A.card from card_image_of_injOn injective)
  let P := iso.toEquiv.trans e.symm
  have key (i : Fin A.card) : h (P i).val=(iso i).val :=
    congrArg Subtype.val (e.apply_symm_apply (iso i))
  refine ⟨P,?_⟩
  intro i j ij
  simp only [key]
  exact iso.strictMono ij

/-- An ordering in a chamber is weakly sorted by the value at either
boundary of that chamber. An inversion of two boundary projections would
put their explicit rational crossing strictly between the two parameters. -/
theorem monotone_at_boundary {α : Type*} {A : Finset α} {U V : α → ℚ}
    (injective : Set.InjOn U (A : Set α)) {n : ℕ} (P : Fin n ≃ ↥A) (l t : ℚ)
    (ordered : StrictMono (fun i => height U V l (P i).val))
    (gap : ∀ e∈eventTimes A U V, ¬((l<e ∧ e<t) ∨ (t<e ∧ e<l))) :
    Monotone (fun i => height U V t (P i).val) := by
  intro i j le
  rcases lt_or_eq_of_le le with lt|rfl
  · let x := (P i).val
    let y := (P j).val
    have distinct : x≠y := fun h => lt.ne (P.injective (Subtype.ext h))
    have du : U x≠U y := fun h => distinct (injective (P i).property (P j).property h)
    have inside : meeting U V x y∈eventTimes A U V := mem_image.mpr
      ⟨(x,y),mem_offDiag.mpr ⟨(P i).property,(P j).property,distinct⟩,rfl⟩
    have neg : (U x-U y)*(meeting U V x y-l)<0 := by
      rw [←height_difference du]
      exact sub_neg.mpr (ordered lt)
    by_contra! reversed
    have pos : 0<(U x-U y)*(meeting U V x y-t) := by
      rw [←height_difference du]
      exact sub_pos.mpr reversed
    apply gap _ inside
    rcases mul_neg_iff.mp neg with hn|hn <;> rcases mul_pos_iff.mp pos with hp|hp
    all_goals first
      | exact Or.inl ⟨by linarith only [hn.2,hp.2],by linarith only [hn.2,hp.2]⟩
      | exact Or.inr ⟨by linarith only [hn.2,hp.2],by linarith only [hn.2,hp.2]⟩
      | exfalso; linarith only [hn.1,hp.1]
  · exact le_rfl

/-- Same labelling at the two ends of the sweep gives opposite strict
orders. Therefore selecting its reverse permutation at the right endpoint
interchanges the two half sets when the cardinality is even. -/
theorem opposite_end_orders {α : Type*} {A : Finset α} {U V : α → ℚ}
    (injective : Set.InjOn U (A : Set α)) :
    ∃ l r : ℚ, ∃ P : Fin A.card ≃ ↥A,
      (∀ e∈eventTimes A U V, l<e ∧ e<r) ∧
      StrictMono (fun i => height U V l (P i).val) ∧
      StrictAnti (fun i => height U V r (P i).val) := by
  let E := eventTimes A U V
  obtain ⟨l,r,bounds⟩ : ∃ l r : ℚ, ∀ e∈E, l<e ∧ e<r := by
    by_cases nonempty : E.Nonempty
    · refine ⟨E.min' nonempty-1,E.max' nonempty+1,?_⟩
      intro e he
      have lower := min'_le E e he
      have upper := le_max' E e he
      constructor <;> linarith
    · refine ⟨0,1,?_⟩
      intro e he
      exact (nonempty ⟨e,he⟩).elim
  obtain ⟨P,sorted⟩ := exists_rank_order A U injective
  refine ⟨l,r,P,bounds,?_⟩
  have compare {i j : Fin A.card} (ij : i<j) :
      height U V l (P i).val<height U V l (P j).val ∧ height U V r (P j).val<height U V r (P i).val := by
    let x := (P i).val
    let y := (P j).val
    have order : U x<U y := sorted ij
    have diff : x≠y := fun eq => order.ne (congrArg U eq)
    have hit : meeting U V x y∈E := mem_image.mpr
      ⟨(x,y),mem_offDiag.mpr ⟨(P i).property,(P j).property,diff⟩,rfl⟩
    have br := bounds _ hit
    have neg : height U V l x-height U V l y<0 := by
      rw [height_difference order.ne]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr order) (sub_pos.mpr br.1)
    have pos : 0<height U V r x-height U V r y := by
      rw [height_difference order.ne]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr order) (sub_neg.mpr br.2)
    exact ⟨sub_neg.mp neg,sub_pos.mp pos⟩
  exact ⟨fun _ _ h => (compare h).1,fun _ _ h => (compare h).2⟩

end Erdos132.ProjectionSweepOrder

#print axioms Erdos132.ProjectionSweepOrder.separate_in_chamber
#print axioms Erdos132.ProjectionSweepOrder.exists_rank_order
#print axioms Erdos132.ProjectionSweepOrder.monotone_at_boundary

#print axioms Erdos132.ProjectionSweepOrder.opposite_end_orders
