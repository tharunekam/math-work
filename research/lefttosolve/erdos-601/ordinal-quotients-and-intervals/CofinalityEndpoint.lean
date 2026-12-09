import CofinalityIntervalReflection
import RestrictedLexRows

/-! # Bounds at the initial-ordinal cofinality endpoint -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph
open scoped Cardinal

/-- Every inclusive initial segment of an infinite initial ordinal has
cardinality strictly below the indexing cardinal. -/
theorem mk_Iic_initial_lt (k : Cardinal.{0}) (inf : ℵ₀ ≤ k) (i : k.ord.ToType) :
    #(Set.Iic i) < k := by
  have below : #(Set.Iio i) < k := by
    have h := Cardinal.mk_Iio_lt i (by simp)
    simpa only [Cardinal.mk_toType, Cardinal.card_ord] using h
  have one : #({i} : Set k.ord.ToType) < k := by
    simpa only [Cardinal.mk_singleton] using (Cardinal.one_lt_aleph0.trans_le inf)
  have incl : Set.Iic i ⊆ Set.Iio i ∪ {i} := by
    intro x hx
    change x ≤ i at hx
    rcases lt_or_eq_of_le hx with lt | rfl
    · exact Or.inl lt
    · exact Or.inr rfl
  exact (Cardinal.mk_le_mk_of_subset incl).trans_lt ((Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt inf below one))

/-- The upper endpoint κ·ord(cof κ) also reflects positivity when cof(κ)
is infinite. The proof bounds the predecessors of each point, allowing all
cof(κ) rows to be present at once. -/
theorem at_principal_of_at_cofinality_product (κ : Ordinal.{0}) (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (inf : ℵ₀ ≤ κ.cof)
    (good : HasPathOrIndepSetOfType (κ * κ.cof.ord)) :
    HasPathOrIndepSetOfType κ := by
  intro G
  by_cases ray : HasRay G
  · exact Or.inl ray
  right
  by_contra absent
  let I := κ.cof.ord.ToType
  have size : typeLT (I ×ₗ κ.ToType) = κ * κ.cof.ord := by
    rw [OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType, Ordinal.type_toType]
  rcases OMA.Erdos601EHM.hasPathOrIndep_of_orderIso size good (graphRows I G) with
    path | ⟨S, independent, full⟩
  · exact ray (ray_of_graphRows G path)
  · have small (i : I) : typeLT ({x : κ.ToType | toLex (i,x) ∈ S} : Set _) < κ := by
      let B := ({x : κ.ToType | toLex (i,x) ∈ S} : Set _)
      have bound : typeLT B ≤ κ := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
      exact lt_of_le_of_ne bound (fun eq => absent ⟨B, independent_graphRows_section G S independent i, eq⟩)
    have bound := type_le_principal_of_small_index_prefixes S κ pos closed (mk_Iic_initial_lt κ.cof inf) small
    have one : 1 < κ.cof.ord := Ordinal.one_lt_omega0.trans_le (by
      simpa only [← Cardinal.ord_aleph0] using (Cardinal.ord_le_ord.mpr inf))
    have strict : κ < κ * κ.cof.ord := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one pos
    exact strict.not_ge (full ▸ bound)

/-- Closed-interval form of the cofinality transfer principle. -/
theorem at_principal_of_at_cofinality_closed_interval {κ β : Ordinal.{0}} (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (inf : ℵ₀ ≤ κ.cof) (lo : κ ≤ β)
    (hi : β ≤ κ * κ.cof.ord) (good : HasPathOrIndepSetOfType β) :
    HasPathOrIndepSetOfType κ := by
  rcases hi.lt_or_eq with less | rfl
  · exact at_principal_of_at_cofinality_interval pos closed lo less good
  · exact at_principal_of_at_cofinality_product κ pos closed inf good

end OrdinalRay

#print axioms OrdinalRay.mk_Iic_initial_lt
#print axioms OrdinalRay.at_principal_of_at_cofinality_product
#print axioms OrdinalRay.at_principal_of_at_cofinality_closed_interval
