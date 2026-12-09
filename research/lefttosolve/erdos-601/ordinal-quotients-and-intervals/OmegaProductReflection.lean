import NatLexSubsetType
import GraphRows

/-! # Reflection from omega-fold ordinal products -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph

/-- A positive omega-fold repetition of a nonzero additively principal
ordinal forces the original ordinal to be positive. This also covers
principal ordinals of countable cofinality. -/
theorem at_principal_of_at_mul_omega (κ : Ordinal.{0}) (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (good : HasPathOrIndepSetOfType (κ * ω)) :
    HasPathOrIndepSetOfType κ := by
  intro G
  by_cases ray : HasRay G
  · exact Or.inl ray
  right
  by_contra absent
  let X := ℕ ×ₗ κ.ToType
  have size : typeLT X = κ * ω := by
    rw [OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType, Ordinal.type_nat_lt]
  rcases OMA.Erdos601EHM.hasPathOrIndep_of_orderIso size good (graphRows ℕ G) with
    path | ⟨S, independent, full⟩
  · exact ray (ray_of_graphRows G path)
  · have small (i : ℕ) : typeLT ({x : κ.ToType | toLex (i,x) ∈ S} : Set _) < κ := by
      let B := ({x : κ.ToType | toLex (i,x) ∈ S} : Set _)
      have bound : typeLT B ≤ κ := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
      exact lt_of_le_of_ne bound (fun eq => absent ⟨B, independent_graphRows_section G S independent i, eq⟩)
    have bound := type_le_of_all_nat_rows_short S κ pos closed small
    have strict : κ < κ * ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left Ordinal.one_lt_omega0 pos
    exact strict.not_ge (full ▸ bound)

end OrdinalRay

#print axioms OrdinalRay.at_principal_of_at_mul_omega
