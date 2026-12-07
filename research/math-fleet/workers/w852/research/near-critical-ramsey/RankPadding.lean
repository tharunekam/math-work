import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace RankPadding

variable {ι : Type*} [DecidableEq ι]

def touched (errors : Finset (ι × ι)) : Finset ι :=
  errors.image Prod.fst ∪ errors.image Prod.snd

theorem touched_card (errors : Finset (ι × ι)) :
    (touched errors).card ≤ 2 * errors.card := by
  have hu := Finset.card_union_le (errors.image Prod.fst) (errors.image Prod.snd)
  have ha : (errors.image Prod.fst).card ≤ errors.card := Finset.card_image_le
  have hb : (errors.image Prod.snd).card ≤ errors.card := Finset.card_image_le
  unfold touched
  omega

/-- Representatives for the row and the column can be chosen distinct, so
the identity entry is a prescribed off-diagonal one. -/
theorem two_untouched (clique : Finset ι) (errors : Finset (ι × ι))
    (h : 2 * errors.card + 2 ≤ clique.card) :
    ∃ a ∈ clique, ∃ b ∈ clique,
      a ≠ b ∧ a ∉ touched errors ∧ b ∉ touched errors := by
  have ht := touched_card errors
  have hdiff : clique.card ≤ (clique \ touched errors).card + (touched errors).card :=
    Finset.card_le_card_sdiff_add_card
  have htwo : 1 < (clique \ touched errors).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  exact ⟨a, (Finset.mem_sdiff.mp ha).1, b, (Finset.mem_sdiff.mp hb).1,
    hab, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2⟩

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- Image of the protected identity block alongside the old matrix. -/
def rangeEquiv (A : V →ₗ[K] W) :
    (LinearMap.range A × U) ≃ₗ[K]
      LinearMap.range (A.prodMap (LinearMap.id : U →ₗ[K] U)) where
  toFun z := ⟨(z.1.val,z.2), by
    obtain ⟨v, hv⟩ := z.1.property
    exact ⟨(v,z.2), Prod.ext hv rfl⟩⟩
  invFun z := (⟨z.val.1, by
    obtain ⟨v,hv⟩ := z.property
    exact ⟨v.1, congrArg Prod.fst hv⟩⟩, z.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_guarded [FiniteDimensional K W] [FiniteDimensional K U]
    (A : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range (A.prodMap (LinearMap.id : U →ₗ[K] U))) =
      Module.finrank K (LinearMap.range A) + Module.finrank K U := by
  calc
    _ = Module.finrank K (LinearMap.range A × U) :=
      (rangeEquiv (U := U) A).finrank_eq.symm
    _ = _ := Module.finrank_prod

end RankPadding

#print axioms RankPadding.touched_card
#print axioms RankPadding.two_untouched
#print axioms RankPadding.rangeEquiv
#print axioms RankPadding.rank_guarded
