import CountablePointPartitions
import HomogeneousOrdinalProducts

/-! # Partition properties of products of different cardinalities -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set
open scoped Cardinal

/-- A homogeneous order embedding makes its color class large enough
to apply the graph partition theorem. -/
theorem natPointPartition_of_homogeneous_copies (α : Ordinal.{0})
    (copies : HomogeneousOrderCopies ℕ (fun x y : α.ToType => x < y)) : NatPointPartition α α := by
  intro c
  obtain ⟨n,e,same⟩ := copies c
  let f : α.ToType → c ⁻¹' {n} := fun x => ⟨e x, same x⟩
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  exact ⟨n, (Ordinal.type_toType α).symm.le.trans
    ((RelEmbedding.ofMonotone f (fun _ _ h => mono h)).ordinal_type_le)⟩

/-- Products of any nonempty finite list of initial ordinals of
uncountable cofinality satisfy the unrestricted ray-or-independent-set
alternative. The factors may be unequal, may be singular, and their
order is preserved. -/
theorem partition_finite_mixed_cardinal_product (factors : List Cardinal.{0}) (last : Cardinal.{0})
    (infLast : ℵ₀ ≤ last) (cfLast : ℵ₀ < last.ord.cof)
    (large : ∀ κ ∈ factors, ℵ₀ ≤ κ ∧ ℵ₀ < κ.ord.cof) :
    HasPathOrIndepSetOfType ((factors.map Cardinal.ord).prod * last.ord) := by
  apply partition_of_natPointPartition
  apply natPointPartition_of_homogeneous_copies
  induction factors with
  | nil =>
    rw [List.map_nil,List.prod_nil,one_mul]
    exact homogeneous_initial_ordinal ℕ last infLast
      (show #ℕ < last.ord.cof by simpa only [Cardinal.mk_nat] using cfLast)
  | cons κ tail ih =>
    have first := large κ (by simp)
    have rest := ih (fun μ h => large μ (by simp [h]))
    rw [List.map_cons,List.prod_cons,mul_assoc]
    exact homogeneous_ordinal_mul _ _ (homogeneous_initial_ordinal ℕ κ first.1
      (by simpa only [Cardinal.mk_nat] using first.2)) rest

end OrdinalRay

#print axioms OrdinalRay.natPointPartition_of_homogeneous_copies
#print axioms OrdinalRay.partition_finite_mixed_cardinal_product
