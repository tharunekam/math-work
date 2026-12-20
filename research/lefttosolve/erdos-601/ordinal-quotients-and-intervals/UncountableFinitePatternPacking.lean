import FullFiniteRowIndependence

/-! # Packing finite patterns at uncountable cardinals -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- At every uncountable cardinal, a family of nonempty finite vertex sets
has a transversal smaller than that cardinal or has that many pairwise
disjoint members with no edges between them in a rayless graph. Finite
set sizes may vary without any common finite bound. -/
theorem uncountable_finite_pattern_packing_iff {I : Type} (G : SimpleGraph I)
    (ray : ¬ HasRay G) (κ : Cardinal.{0}) (unc : ℵ₀ < κ) (P : Finset I → Prop) :
    (∀ C : Set I, #C < κ → ∃ F : Finset I, P F ∧ F.Nonempty ∧ ∀ x ∈ F, x ∉ C) ↔
      ∃ F : κ.ord.ToType → Finset I, (∀ i, P (F i) ∧ (F i).Nonempty) ∧
        ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  let O := κ.ord.ToType
  have cardO : #O = κ := by simp [O]
  constructor
  · intro free
    let Good (i : O) (old : ∀ j : O, j < i → Finset I) (F : Finset I) :=
      P F ∧ F.Nonempty ∧ ∀ j (h : j < i), ∀ x ∈ F, x ∉ old j h
    have next (i : O) (old : ∀ j : O, j < i → Finset I) : ∃ F, Good i old F := by
      let parts (j : Set.Iio i) : Set I := old j.val j.property
      have count (j : Set.Iio i) : #(parts j) ≤ ℵ₀ := Cardinal.mk_le_aleph0
      have small : #(⋃ j, parts j) < κ := (Cardinal.mk_iUnion_le parts).trans_lt
        (Cardinal.mul_lt_of_lt unc.le ((Cardinal.mk_Iio_lt i (by change (#O).ord = Ordinal.type (fun x y : O => x < y); simp [O])).trans_eq cardO) ((ciSup_le' count).trans_lt unc))
      obtain ⟨F,g,ne,miss⟩ := free _ small
      exact ⟨F,g,ne,fun j h x hx mem => miss x hx (Set.mem_iUnion.mpr ⟨⟨j,h⟩,mem⟩)⟩
    let pick (i : O) (old : ∀ j : O, j < i → Finset I) := (next i old).choose
    let E : O → Finset I := wellFounded_lt.fix pick
    have eqn (i : O) : E i = pick i (fun j _ => E j) := WellFounded.fix_eq _ _ _
    have spec (i : O) : Good i (fun j _ => E j) (E i) :=
      (congrArg (Good i (fun j _ => E j)) (eqn i)).mpr (next i (fun j _ => E j)).choose_spec
    have disjoint {i j : O} (ij : i ≠ j) {x y : I} (hx : x ∈ E i) (hy : y ∈ E j) : x ≠ y := by
      rintro rfl
      rcases lt_or_gt_of_ne ij with earlier | later
      · exact (spec j).2.2 i earlier x hy hx
      · exact (spec i).2.2 j later x hx hy
    let v (z : Σ i : O, (E i : Set I)) : I := z.2.val
    have inj : Function.Injective v := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij : i = j := by by_contra ne; exact disjoint ne x.property y.property eq
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext eq)
    let K := G.comap v
    have rayK : ¬ HasRay K := by
      rintro ⟨f,distinct,edge⟩
      exact ray ⟨v ∘ f,inj.comp distinct,edge⟩
    obtain ⟨A,_,size,ind⟩ := full_independent_finite_rows K rayK Set.univ
      (by simpa [cardO] using unc)
    have cardA : #A = #O := by simpa using size
    let e : O ≃ A := (Cardinal.eq.mp cardA.symm).some
    refine ⟨fun i => E (e i).val,fun i => ⟨(spec _).1,(spec _).2.1⟩,?_⟩
    intro i j ij x hx y hy
    have ne : (e i).val ≠ (e j).val := fun h => ij (e.injective (Subtype.ext h))
    exact ⟨disjoint ne hx hy,fun edge =>
      ind (e i).property (e j).property ne ⟨ne,⟨x,hx⟩,⟨y,hy⟩,edge⟩⟩
  · rintro ⟨F,good,apart⟩ C small
    by_contra no
    have hits (i : O) : ∃ x ∈ F i, x ∈ C := by
      by_contra none
      exact no ⟨F i,(good i).1,(good i).2,fun x hx hc => none ⟨x,hx,hc⟩⟩
    choose x hx hc using hits
    let t : O → C := fun i => ⟨x i,hc i⟩
    have inj : Function.Injective t := by
      intro i j eq
      by_contra ne
      exact (apart i j ne _ (hx i) _ (hx j)).1 (congrArg (fun z : C => z.val) eq)
    exact small.not_ge (cardO ▸ Cardinal.mk_le_of_injective inj)

end OrdinalRay

#print axioms OrdinalRay.uncountable_finite_pattern_packing_iff
