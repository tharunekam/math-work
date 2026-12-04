/- SPDX-License-Identifier: Apache-2.0 -/
import W19PrincipalBicliques

/-! An excluded ordered induced biclique on a prescribed full suborder
forces a full independent subset of that same suborder. -/
namespace W19ExcludedOrderedBiclique
open Ordinal Set
open scoped SimpleGraph

noncomputable abbrev target (γ : Ordinal.{0}) : Ordinal.{0} := (ω : Ordinal.{0})^(ω^γ)

theorem independent (γ : Ordinal.{0}) (count : γ.card ≤ Cardinal.aleph0) (nonzero : γ ≠ 0)
    (G : SimpleGraph (target γ).ToType) (tri : G.CliqueFree 3)
    (S : Set (target γ).ToType) (full : typeLT S = target γ)
    (k : ℕ) (δ : Ordinal.{0}) (proper : δ < target γ)
    (absent : ¬∃ f : completeBipartiteGraph (Fin k) δ.ToType ↪g G,
      range f ⊆ S ∧ StrictMono (fun x : δ.ToType => f (.inr x))) :
    ∃ I ⊆ S, G.IsIndepSet I ∧ typeLT I = target γ := by
  have small : (target γ).card ≤ Cardinal.aleph0 :=
    (W19OrdinalFrontier.countable_omega_power_iff _).mpr
      ((W19OrdinalFrontier.countable_omega_power_iff _).mpr count)
  have : Countable (target γ).ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using small)
  have : Nonempty (target γ).ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  by_contra! no
  have law : W19PrincipalGuardCenters.LawAt (typeLT (target γ).ToType) (k+1) :=
    W19PrincipalCommonRanks.all_arities nonzero (type_toType (target γ)) (k+1)
  apply absent
  apply W19PrincipalBicliques.embed G tri S k δ
  exact law G S ((type_toType _).le.trans_eq full.symm)
    (fun I hI hi eq => no I hI hi (eq.trans (type_toType _))) δ
    (proper.trans_eq (type_toType _).symm)

/-- The first open finite-height exponent γ = 3. -/
theorem height_three (G : SimpleGraph (target 3).ToType) (tri : G.CliqueFree 3)
    (S : Set (target 3).ToType) (full : typeLT S = target 3)
    (k : ℕ) (δ : Ordinal.{0}) (proper : δ < target 3)
    (absent : ¬∃ f : completeBipartiteGraph (Fin k) δ.ToType ↪g G,
      range f ⊆ S ∧ StrictMono (fun x : δ.ToType => f (.inr x))) :
    ∃ I ⊆ S, G.IsIndepSet I ∧ typeLT I = target 3 := by
  apply independent 3 _ (by norm_num) G tri S full k δ proper absent
  exact (card_lt_aleph0.mpr (natCast_lt_omega0 3)).le

end W19ExcludedOrderedBiclique
