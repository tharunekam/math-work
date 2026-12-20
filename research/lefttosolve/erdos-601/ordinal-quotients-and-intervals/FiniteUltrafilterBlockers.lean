import InfiniteCodegreeClosure
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace OrdinalRay

open Set SimpleGraph Filter

/-- There is a free ultrafilter concentrating on any prescribed infinite vertex set. -/
theorem exists_free_ultrafilter_on {V : Type} (A : Set V) (large : A.Infinite) :
    ∃ U : Ultrafilter V, (U : Filter V) ≤ cofinite ∧ A ∈ U := by
  let L : Filter V := cofinite ⊓ principal A
  have : L.NeBot := by
    apply inf_principal_neBot_iff.mpr
    intro S hS
    by_contra empty
    apply large
    apply (mem_cofinite.mp hS).subset
    intro x hx hxs
    exact empty ⟨x,hxs,hx⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le L
  refine ⟨U,hU.trans inf_le_left,?_⟩
  exact (show (U : Filter V) ≤ principal A from hU.trans inf_le_right) (by simp)

/-- Members of a free filter are infinite. -/
theorem infinite_of_mem_free_ultrafilter {V : Type} (U : Ultrafilter V)
    (free : (U : Filter V) ≤ cofinite) {S : Set V} (hS : S ∈ U) : S.Infinite := by
  intro finite
  have c : Sᶜ ∈ (U : Filter V) := free (mem_cofinite.mpr (by simpa using finite))
  exact (Ultrafilter.compl_mem_iff_notMem.mp c) hS

/-- For each infinite reservoir, one finite set of exceptional vertices suffices for
all finite extension requests. Any finite list disjoint from it leaves infinitely
many reservoir points adjacent to none of the listed vertices. -/
theorem finite_blockers_for_infinite_reservoir {V : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (A : Set V) (large : A.Infinite) :
    ∃ B : Set V, B.Finite ∧ ∀ F : Finset V, (∀ x ∈ F, x ∉ B) →
      {y ∈ A | ∀ x ∈ F, ¬ G.Adj x y}.Infinite := by
  classical
  obtain ⟨U,free,onA⟩ := exists_free_ultrafilter_on A large
  let B := {x : V | G.neighborSet x ∈ U}
  have finite : B.Finite := finite_large_neighborhoods G rayless (fun S => S ∈ U)
    (fun _ _ h k => infinite_of_mem_free_ultrafilter U free (inter_mem h k))
  refine ⟨B,finite,?_⟩
  intro F safe
  have each (x : V) (hx : x ∈ F) : (G.neighborSet x)ᶜ ∈ U :=
    Ultrafilter.compl_mem_iff_notMem.mpr (safe x hx)
  have common : (⋂ x ∈ F, (G.neighborSet x)ᶜ) ∈ (U : Filter V) :=
    (biInter_finset_mem F).mpr each
  apply infinite_of_mem_free_ultrafilter U free
  apply mem_of_superset (inter_mem onA common)
  rintro y ⟨inA,all⟩
  exact ⟨inA,fun x hx => (Set.mem_iInter.mp (Set.mem_iInter.mp all x) hx)⟩

/-- If the finite-blocker conclusion fails for one infinite reservoir, the graph has a ray. -/
theorem hasRay_of_unavoidable_finite_cover {V : Type} (G : SimpleGraph V)
    (A : Set V) (large : A.Infinite)
    (cover : ∀ B : Set V, B.Finite → ∃ F : Finset V, (∀ x ∈ F, x ∉ B) ∧
      {y ∈ A | ∀ x ∈ F, ¬ G.Adj x y}.Finite) : HasRay G := by
  by_contra rayless
  obtain ⟨B,fin,good⟩ := finite_blockers_for_infinite_reservoir G rayless A large
  obtain ⟨F,safe,bad⟩ := cover B fin
  exact good F safe bad

end OrdinalRay

#print axioms OrdinalRay.exists_free_ultrafilter_on
#print axioms OrdinalRay.infinite_of_mem_free_ultrafilter
#print axioms OrdinalRay.finite_blockers_for_infinite_reservoir
#print axioms OrdinalRay.hasRay_of_unavoidable_finite_cover
