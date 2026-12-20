import SmallIndexOrdinalProduct
import UniformLexRows
import ShortTailGraphReflection
import GraphRows
import Mathlib.SetTheory.Cardinal.Regular

/-! # Reflection on intervals controlled by cofinality -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph
open scoped Cardinal

/-- For a nonzero additively principal κ, a positive repetition κ·γ
with a nonempty indexing order of cardinality below cof(κ) forces P(κ). -/
theorem at_principal_of_at_small_multiple {κ γ : Ordinal.{0}} (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (nonempty : γ ≠ 0)
    (small : γ.card < κ.cof) (good : HasPathOrIndepSetOfType (κ * γ)) :
    HasPathOrIndepSetOfType κ := by
  intro G
  by_cases ray : HasRay G
  · exact Or.inl ray
  right
  by_contra absent
  let X := γ.ToType ×ₗ κ.ToType
  have size : typeLT X = κ * γ := by
    rw [OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType, Ordinal.type_toType]
  rcases OMA.Erdos601EHM.hasPathOrIndep_of_orderIso size good (graphRows γ.ToType G) with
    path | ⟨S, independent, full⟩
  · exact ray (ray_of_graphRows G path)
  · let F (i : γ.ToType) := typeLT ({x : κ.ToType | toLex (i,x) ∈ S} : Set _)
    have below (i : γ.ToType) : F i < κ := by
      let B := ({x : κ.ToType | toLex (i,x) ∈ S} : Set _)
      have bound : typeLT B ≤ κ := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
      exact lt_of_le_of_ne bound (fun eq => absent ⟨B, independent_graphRows_section G S independent i, eq⟩)
    have upper : (⨆ i, F i) < κ :=
      Ordinal.iSup_lt_of_lt_cof (by simpa only [Cardinal.mk_toType] using small) below
    have bound := lex_subset_type_le_uniform_rows S (⨆ i, F i) (Ordinal.le_iSup F)
    rw [Ordinal.type_toType] at bound
    have fewer := bound.trans_lt (mul_lt_principal_of_small_index pos closed upper γ small)
    have many : κ ≤ κ * γ := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_ne_zero.mpr nonempty) κ
    exact fewer.not_ge (full.symm ▸ many)

/-- Failure propagates throughout [κ, κ·ord(cof κ)) for every positive
additively principal κ. In this statement multiplication and the interval
are ordinal, and only the index cardinality is bounded by cofinality. -/
theorem at_principal_of_at_cofinality_interval {κ β : Ordinal.{0}} (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (lo : κ ≤ β)
    (hi : β < κ * κ.cof.ord) (good : HasPathOrIndepSetOfType β) :
    HasPathOrIndepSetOfType κ := by
  let q := β / κ
  let r := β % κ
  have split : κ * q + r = β := Ordinal.div_add_mod _ _
  have short : r < κ := Ordinal.mod_lt _ pos.ne'
  have below : q < κ.cof.ord := (Ordinal.lt_mul_iff_div_lt pos.ne').mp hi
  have nz : q ≠ 0 := by
    intro z
    have eq : r = β := by simpa [z] using split
    exact short.not_ge (eq.symm ▸ lo)
  exact at_principal_of_at_small_multiple pos closed nz (Cardinal.lt_ord.mp below)
    (at_multiple_of_at_add_short closed short (split.symm ▸ good))

end OrdinalRay

#print axioms OrdinalRay.at_principal_of_at_small_multiple
#print axioms OrdinalRay.at_principal_of_at_cofinality_interval
