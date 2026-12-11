import SmallNeighborhoods
import NestedCliqueExtensions

namespace OrdinalRay

open Set Cardinal SimpleGraph Ordinal
open scoped Cardinal

/-- At regular κ, any κ-sized vertex set has a full independent subset or a
vertex with κ neighbors still inside the set. -/
theorem full_independent_or_large_relative_neighborhood {V : Type} {κ : Cardinal}
    (reg : κ.IsRegular) (G : SimpleGraph V) (A : Set V) (many : κ ≤ #A) :
    (∃ S ⊆ A, κ ≤ #S ∧ G.IsIndepSet S) ∨
      ∃ x ∈ A, κ ≤ #(A ∩ G.neighborSet x : Set V) := by
  classical
  by_cases large : ∃ x ∈ A, κ ≤ #(A ∩ G.neighborSet x : Set V)
  · exact Or.inr large
  left
  let H := G.induce A
  have deg (x : A) : #(H.neighborSet x) < κ := by
    have e : H.neighborSet x ≃ (A ∩ G.neighborSet x.val : Set V) :=
      ⟨fun y => ⟨y.val.val,y.val.property,y.property⟩,
        fun y => ⟨⟨y.val,y.property.1⟩,y.property.2⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Cardinal.mk_congr e).trans_lt (lt_of_not_ge (fun h => large ⟨x.val,x.property,h⟩))
  let K := κ.ord.ToType
  have size : #K = κ := by simp [K]
  have initial (i : K) : #(Set.Iio i : Set K) < κ :=
    (Cardinal.mk_Iio_lt i (by change (#κ.ord.ToType).ord = typeLT κ.ord.ToType; simp)).trans_eq size
  obtain ⟨f,_,inj,avoid⟩ := independent_schedule_small_neighborhoods reg.aleph0_le initial H
    (smallNeighborhoodUnions_of_regular reg H deg) (fun _ => Set.univ)
    (fun _ => by simpa only [Cardinal.mk_univ] using many)
  let g (i : K) : V := (f i).val
  have gi : Function.Injective g := Subtype.val_injective.comp inj
  refine ⟨Set.range g,?_,?_,(isIndepSet_iff G).mpr ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (f i).property
  · simpa only [Cardinal.lift_id,size] using (Cardinal.mk_range_eq_of_injective gi).ge
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne edge
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact avoid i j lt edge
    · exact ne rfl
    · exact avoid j i gt edge.symm

/-- If a regular-sized set has no independent subset of the same size, it
contains an infinite clique such that every finite prefix has κ common neighbors
inside the original set. -/
theorem countable_clique_with_full_common_neighborhoods {V : Type} {κ : Cardinal}
    (reg : κ.IsRegular) (G : SimpleGraph V) (J : Set V) (start : κ ≤ #J)
    (absent : ∀ S ⊆ J, κ ≤ #S → ¬ G.IsIndepSet S) :
    ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, f i ∈ J) ∧ (∀ i j, i < j → G.Adj (f i) (f j)) ∧
      ∀ n, κ ≤ #({y ∈ J | ∀ i, i < n → G.Adj (f i) y} : Set V) := by
  let L (A : Set V) := A ⊆ J ∧ κ ≤ #A
  have ext (A : Set V) (h : L A) : ∃ x, x ∈ A ∧ L (A ∩ G.neighborSet x) := by
    rcases full_independent_or_large_relative_neighborhood reg G A h.2 with ⟨S,sub,size,ind⟩ | ⟨x,hx,high⟩
    · exact (absent S (sub.trans h.1) size ind).elim
    · exact ⟨x,hx,(fun _ hy => h.1 hy.1),high⟩
  obtain ⟨f,inj,inside,clique,deep⟩ := clique_with_large_prefix_extensions G.Adj G.loopless.irrefl
    (fun P => L {x | P x}) (fun x => x ∈ J) ⟨Subset.rfl,start⟩ (fun A h => ext {x | A x} h)
  refine ⟨f,(fun _ _ eq => inj _ _ eq),inside,clique,?_⟩
  intro n
  obtain ⟨A,large,sub⟩ := deep n
  exact large.2.trans (Cardinal.mk_le_mk_of_subset (fun y h => sub y h))

end OrdinalRay

#print axioms OrdinalRay.full_independent_or_large_relative_neighborhood
#print axioms OrdinalRay.countable_clique_with_full_common_neighborhoods
