import SingularCardinalLayers
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Finset.Image

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- A finite-valued map has two full cross-free rows whenever the smaller
row has cardinality below the cofinality of the larger target. -/
theorem cross_free_rows_of_cofinality_gap {V : Type} (A B : Set V) (κ : Cardinal)
    (infinite : ℵ₀ ≤ #A) (gap : #A < κ.ord.cof) (big : κ ≤ #B) (F : V → Finset V) :
    ∃ C D : Set V, C ⊆ A ∧ D ⊆ B ∧ #A ≤ #C ∧ κ ≤ #D ∧
      ∀ x ∈ C, ∀ y ∈ D, x ≠ y ∧ y ∉ F x ∧ x ∉ F y := by
  classical
  let _ : Infinite A := Cardinal.aleph0_le_mk_iff.mp infinite
  have infκ : ℵ₀ ≤ κ := infinite.trans (gap.le.trans (Ordinal.cof_ord_le κ))
  let footprint (a : A) : Set V := ↑(insert a.val (F a.val) : Finset V)
  let U := ⋃ a : A, footprint a
  have small : #U < κ := union_below_cofinality κ infκ gap footprint (fun a =>
    ((Finset.finite_toSet _).lt_aleph0).trans_le infκ)
  have plenty : κ ≤ #(B \ U : Set V) := large_after_deletion κ infκ B U big small
  let pattern (y : (B \ U : Set V)) : Finset A := (F y.val).subtype (fun x => x ∈ A)
  have few : #(Finset A) < κ.ord.cof := (Cardinal.mk_finset_of_infinite A).trans_lt gap
  obtain ⟨P,D,sub,card,constant⟩ := Cardinal.infinite_pigeonhole_set pattern κ plenty infκ few
  let bad : Set V := Subtype.val '' (P : Set A)
  have finite : bad.Finite := P.finite_toSet.image Subtype.val
  refine ⟨A \ bad,D,(fun _ h => h.1),fun y hy => (sub hy).1,
    large_after_deletion (#A) infinite A bad le_rfl (finite.lt_aleph0.trans_le infinite),card,?_⟩
  intro x hx y hy
  let a : A := ⟨x,hx.1⟩
  have outside : y ∉ footprint a := fun h => (sub hy).2 (Set.mem_iUnion.mpr ⟨a,h⟩)
  refine ⟨fun eq => outside (by simp [footprint, a, ← eq]),fun h => outside (Finset.mem_insert_of_mem h),?_⟩
  intro h
  have occ : a ∈ pattern ⟨y,sub hy⟩ := Finset.mem_subtype.mpr h
  rw [constant hy] at occ
  exact hx.2 ⟨a,occ,rfl⟩

end OrdinalRay

#print axioms OrdinalRay.cross_free_rows_of_cofinality_gap
