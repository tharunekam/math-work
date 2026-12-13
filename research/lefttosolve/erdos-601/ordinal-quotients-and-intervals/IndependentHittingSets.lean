import IndependentConditionForcing
import FiniteUltrafilterBlockers

namespace OrdinalRay

open Set SimpleGraph Filter

/-- A countable-chain-condition generic filter turns local finite extension into
one independent set meeting every prescribed target simultaneously. -/
theorem independent_hitting_set_of_martin {V I : Type} (ma : MartinAxiomFor I)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (W : Set V) (A : I → Set V)
    (extend : ∀ i (p : IndependentCondition G W),
      ∃ x ∈ W, x ∈ A i ∧ ∀ y ∈ p.val, ¬ G.Adj y x) :
    ∃ S : Set V, S ⊆ W ∧ G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  classical
  let D (i : I) : Set (IndependentCondition G W) := {p | ∃ x ∈ p.val, x ∈ A i}
  have dense (i : I) (p : IndependentCondition G W) : ∃ q ∈ D i, p ≤ q := by
    obtain ⟨x,hW,hA,good⟩ := extend i p
    let one : IndependentCondition G W := ⟨{x},by simpa using hW,by simp⟩
    have ok : ∀ y ∈ p.val, ∀ z ∈ one.val, ¬ G.Adj y z := by
      intro y hy z hz
      have eq : z = x := Finset.mem_singleton.mp hz
      exact eq ▸ good y hy
    obtain ⟨q,pq,xq⟩ := (independent_conditions_compatible_iff G W p one).mpr ok
    exact ⟨q,⟨x,xq (Finset.mem_singleton_self _),hA⟩,pq⟩
  obtain ⟨F,_,directed,hits⟩ := ma _ (independent_condition_ccc G rayless W) D dense
  let S := {x : V | ∃ p ∈ F, x ∈ p.val}
  refine ⟨S,?_,(isIndepSet_iff G).mpr ?_,?_⟩
  · rintro x ⟨p,_,hx⟩
    exact p.property.1 hx
  · rintro x ⟨p,hp,hx⟩ y ⟨q,hq,hy⟩ ne
    obtain ⟨r,_,pr,qr⟩ := directed p hp q hq
    exact (isIndepSet_iff G).mp r.property.2 (pr hx) (qr hy) ne
  · intro i
    obtain ⟨p,hp,x,hx,hA⟩ := hits i
    exact ⟨x,⟨p,hp,hx⟩,hA⟩

/-- If the permitted set and each target belong to its associated ultrafilter and
the permitted vertices have small neighborhoods there, every finite condition can
be extended into that target. -/
theorem independent_hitting_set_of_ultrafilters {V I : Type} (ma : MartinAxiomFor I)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (W : Set V) (A : I → Set V)
    (U : I → Ultrafilter V) (onW : ∀ i, W ∈ U i) (onA : ∀ i, A i ∈ U i)
    (safe : ∀ i x, x ∈ W → G.neighborSet x ∉ U i) :
    ∃ S : Set V, S ⊆ W ∧ G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  classical
  apply independent_hitting_set_of_martin ma G rayless W A
  intro i p
  have each (x : V) (hx : x ∈ p.val) : (G.neighborSet x)ᶜ ∈ U i :=
    Ultrafilter.compl_mem_iff_notMem.mpr (safe i x (p.property.1 hx))
  have all : (⋂ x ∈ p.val, (G.neighborSet x)ᶜ) ∈ (U i : Filter V) :=
    (biInter_finset_mem p.val).mpr each
  obtain ⟨x,hx,mem⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem (onW i) (onA i)) all)
  exact ⟨x,hx.1,hx.2,fun y hy => Set.mem_iInter.mp (Set.mem_iInter.mp mem y) hy⟩

/-- The obstruction at each target is finite. Removing their union succeeds whenever
its complement is large in every target filter. -/
theorem independent_hitting_set_of_small_blocker_union {V I : Type} (ma : MartinAxiomFor I)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (U : I → Ultrafilter V)
    (free : ∀ i, (U i : Filter V) ≤ cofinite) (onA : ∀ i, A i ∈ U i) :
    ∃ B : I → Set V, (∀ i, (B i).Finite) ∧
      ((∀ i, (⋃ j, B j)ᶜ ∈ U i) →
        ∃ S : Set V, S ⊆ (⋃ j, B j)ᶜ ∧ G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty) := by
  classical
  let B (i : I) := {x : V | G.neighborSet x ∈ U i}
  refine ⟨B,?_,?_⟩
  · intro i
    exact finite_large_neighborhoods G rayless (fun S => S ∈ U i)
      (fun _ _ h k => infinite_of_mem_free_ultrafilter (U i) (free i) (inter_mem h k))
  · intro small
    apply independent_hitting_set_of_ultrafilters ma G rayless _ A U small onA
    intro i x hx bad
    exact hx (Set.mem_iUnion.mpr ⟨i,bad⟩)

end OrdinalRay

#print axioms OrdinalRay.independent_hitting_set_of_martin
#print axioms OrdinalRay.independent_hitting_set_of_ultrafilters
#print axioms OrdinalRay.independent_hitting_set_of_small_blocker_union
