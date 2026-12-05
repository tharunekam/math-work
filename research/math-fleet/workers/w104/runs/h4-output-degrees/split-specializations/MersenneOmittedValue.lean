module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace A401119.MersenneOmittedValue
open Finset
open scoped BigOperators

/-- The complement of an injection from a type one element smaller than a finite
additive group consists of its total group sum minus the sum of the given values. -/
theorem missed_sum {I K : Type*} [Fintype I] [AddCommGroup K] [Fintype K]
    (s : I → K) (hs : Function.Injective s) (hsize : Fintype.card I+1=Fintype.card K) :
    ∀ i, s i ≠ (∑ x : K, x) - ∑ j : I, s j := by
  classical
  let e : I ↪ K := ⟨s,hs⟩
  let V := (Finset.univ : Finset I).map e
  have hc : Vᶜ.card=1 := by
    rw [Finset.card_compl]
    simp only [V,Finset.card_map,Finset.card_univ]
    omega
  obtain ⟨c, hsingle⟩ := Finset.card_eq_one.mp hc
  have hv : (∑ x ∈ V, x) = ∑ j : I, s j := by simp [V,e]
  have h := Finset.sum_add_sum_compl V (fun x : K => x)
  rw [hsingle, Finset.sum_singleton, hv] at h
  have heq : c=(∑ x : K, x)-∑ j : I, s j := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact h
  intro j hj
  have hmem : s j ∈ V := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hcnot : c ∉ V := by
    have hcom : c∈Vᶜ := by rw [hsingle]; simp
    exact Finset.mem_compl.mp hcom
  exact hcnot (by rwa [heq, ← hj])

#print axioms missed_sum
end A401119.MersenneOmittedValue
