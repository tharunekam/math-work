import OriginalCenteredIndicatorAllCubeMoments

open Finset
open scoped BigOperators Classical

namespace E138Regularity.GowersIndicatorTransfer

def actualCubeSite {I G : Type*} [AddCommGroup G] (t : G × (I → G)) (J : Finset I) : G :=
  t.1 + ∑ i ∈ J, t.2 i

/-- Counting starting positions introduces exactly one factor |G|, which cancels the
inverse-group-cardinal probability of each distinct-corner collision. -/
theorem all_bad_physical_starts_and_directions {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ.filter fun t : G × (I → G) => ¬ Function.Injective (actualCubeSite t)).card ≤
      (Fintype.card (Finset I))^2 * Fintype.card (I → G) := by
  classical
  let bad := Finset.univ.filter fun h : I → G =>
    ¬ Function.Injective (fun J : Finset I => ∑ i ∈ J, h i)
  have iff (v : G × (I → G)) :
      Function.Injective (actualCubeSite v) ↔ Function.Injective (fun J : Finset I => ∑ i ∈ J, v.2 i) := by
    constructor
    · intro injective a b same
      exact injective (congrArg (fun z : G => v.1+z) same)
    · intro injective a b same
      exact injective (add_left_cancel same)
  have decompose : (Finset.univ.filter fun t : G × (I → G) => ¬ Function.Injective (actualCubeSite t)) =
      (Finset.univ : Finset G).product bad := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,bad,iff]
  rw [decompose,Finset.card_product,Finset.card_univ]
  exact all_original_colliding_direction_count

/-- Direct normalized-error numerator for original true cubes on the entire group. The
positive atom ultimately chosen via the AP bound belongs to this same physical Bernoulli law. -/
theorem complete_physical_centered_indicator_cube {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] [Fintype G] [DecidableEq G] (F : G → ℝ) (bounded : ∀ x, |F x| ≤ 1)
    (δ : ℝ) (dn : 0 ≤ δ) (du : δ ≤ 1) :
    (∑ t : G × (I → G), ∏ J : Finset I, ((F (actualCubeSite t J)+1)/2-δ)) -
        2*((Fintype.card (Finset I) : ℝ)^2 * Fintype.card (I → G)) ≤
      ∑ z : G → Bool, (∏ x, siteWeight (F x) (z x)) *
        ∑ t : G × (I → G), ∏ J : Finset I, (sampledBit (z (actualCubeSite t J))-δ) := by
  have raw := centered_indicator_all_test_moment F bounded δ dn du (actualCubeSite (I := I) (G := G))
  apply le_trans _ raw
  have num :
      ((Finset.univ.filter fun t : G × (I → G) => ¬ Function.Injective (actualCubeSite t)).card : ℝ) ≤
        (Fintype.card (Finset I):ℝ)^2 * Fintype.card (I → G) := by
    exact_mod_cast all_bad_physical_starts_and_directions (I := I) (G := G)
  linarith only [num]

end E138Regularity.GowersIndicatorTransfer
