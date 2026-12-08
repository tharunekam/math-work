import NatLexSumOrderType
import CanonicalEHM

/-! Order types of subsets of lexicographic products indexed by the natural numbers. -/

namespace OrdinalRay

open Ordinal Set

/-- Compute the order type of every subset of an omega-indexed lexicographic
product, including sparse subsets with empty rows. -/
theorem type_of_nat_lex_subset {X : Type} [LinearOrder X] [WellFoundedLT X]
    (S : Set (ℕ ×ₗ X)) :
    typeLT S = ⨆ n, ordinal_prefix_sum
      (fun i => typeLT ({x : X | toLex (i,x) ∈ S} : Set X)) n := by
  let B (i : ℕ) := ({x : X | toLex (i,x) ∈ S} : Set X)
  let r (i : ℕ) := fun a b : B i => a < b
  let : IsWellOrder (Σ i, B i) (Sigma.Lex (· < ·) r) := nat_sigma_lex_well_order r
  let e : (fun a b : S => a < b) ≃r Sigma.Lex (· < ·) r :=
    { toFun := fun z => ⟨(ofLex z.val).1, ⟨(ofLex z.val).2, z.property⟩⟩
      invFun := fun z => ⟨toLex (z.1, z.2.val), z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        rintro ⟨⟨i,x⟩, hx⟩ ⟨⟨j,y⟩, hy⟩
        constructor
        · intro edge
          cases edge with
          | left _ _ lt => exact Prod.Lex.left _ _ lt
          | right _ _ lt => exact Prod.Lex.right _ lt
        · intro edge
          change Prod.Lex (· < ·) (· < ·) (i,x) (j,y) at edge
          cases edge with
          | left _ _ lt => exact Sigma.Lex.left _ _ lt
          | right _ lt => exact Sigma.Lex.right _ _ lt }
  exact e.ordinalType_congr.trans (nat_lex_sum_type r)

/-- If every row of an omega-indexed lexicographic product has order type
strictly below an additively principal κ, their entire union has type at most κ. -/
theorem type_le_of_all_nat_rows_short {X : Type} [LinearOrder X] [WellFoundedLT X]
    (S : Set (ℕ ×ₗ X)) (κ : Ordinal.{0}) (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ)
    (small : ∀ i : ℕ, typeLT ({x : X | toLex (i,x) ∈ S} : Set X) < κ) :
    typeLT S ≤ κ := by
  rw [type_of_nat_lex_subset]
  apply ciSup_le
  intro n
  apply le_of_lt
  induction n with
  | zero => exact pos
  | succ n ih => exact closed ih (small n)

end OrdinalRay

#print axioms OrdinalRay.type_of_nat_lex_subset
#print axioms OrdinalRay.type_le_of_all_nat_rows_short
