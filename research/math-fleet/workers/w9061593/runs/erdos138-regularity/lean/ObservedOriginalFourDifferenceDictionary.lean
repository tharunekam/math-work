import ProjectedGenuineBandWeights
import OriginalPurityFourierBudget

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The raw marginal is a physical observable before restricting to the
direction-specific Freiman graph. It detects every generator of a Bohr
neighborhood contained in the graph's genuine four-difference set. -/
theorem observed_original_four_difference_dictionary {p : ℕ} [Fact p.Prime] {V : Type*}
    [Fintype V] (S : Finset (ZMod p × V)) (w : ZMod p × V → ℝ)
    (wp : ∀ x, 0 ≤ w x) (marg : ∀ z, physicalMarkMarginal w z ≤ 1)
    {r ε : ℝ} (rp : 0 < r) (ep : 0 ≤ ε) (tiny : 1024*ε ≤ r^8)
    (dense : r*(p:ℝ) ≤ ∑ x, w x)
    (cut : (∑ x, if x ∈ S then 0 else w x) ≤ 8*ε*(∑ x, w x)) :
    ∃ Λ : Finset (AddChar (ZMod p) ℂ), (Λ.card:ℝ)*r^2 ≤ 1024 ∧
      (∀ χ ∈ Λ, r^2/128 ≤ ‖fourierCoeff (fun z => (physicalMarkMarginal w z:ℂ)) χ‖) ∧
      ∀ t : ZMod p, (∀ χ ∈ Λ, 0 ≤ (χ t).re) →
        ∃ q : FiberQuad (S.image Prod.fst : Set (ZMod p)), q.input=t := by
  classical
  let m := physicalMarkMarginal w
  let y := restrictedMarkMarginal w S
  let u := 𝔼 z, m z
  let a := 𝔼 z, y z
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have sumM : (∑ z, m z)=∑ x, w x := (Fintype.sum_prod_type w).symm
  have uEq : u=(∑ x, w x)/(p:ℝ) := by rw [show u=_ from Fintype.expect_eq_sum_div_card _,sumM,ZMod.card]
  have one : u ≤ 1 := by simpa only [Fintype.expect_const] using expect_le_expect (s := univ)
    (fun z _ => marg z)
  have order (z : ZMod p) : 0 ≤ y z ∧ y z ≤ m z := restricted_mark_marginal_range w S wp z
  have capY (z : ZMod p) := (order z).2.trans (marg z)
  have au : a ≤ u := expect_le_expect (fun z _ => (order z).2)
  have ru : r ≤ u := by rw [uEq]; exact (le_div_iff₀ pp).mpr dense
  have lost : u-a=(∑ x, if x ∈ S then 0 else w x)/(p:ℝ) := by
    change (𝔼 z, m z)-(𝔼 z, y z)=_
    rw [←expect_sub_distrib,Fintype.expect_eq_sum_div_card,ZMod.card]
    exact congrArg (fun v : ℝ => v/p) (actual_projected_missing_mass w S)
  have rel : u-a ≤ 8*ε*u := by
    rw [lost,uEq,←mul_div_assoc]
    exact div_le_div_of_nonneg_right cut pp.le
  obtain ⟨ap,a1,half,err⟩ := original_purity_pays_for_observable_spectrum rp ru one au ep tiny rel
  let Λ := originalHeavyChars y a
  have sq : (r/2)^2 ≤ a^2 := pow_le_pow_left₀ (by positivity) half 2
  obtain ⟨count,_,_⟩ := true_weighted_bohr_dictionary y (fun z => ⟨(order z).1,capY z⟩) ap a1 rfl
  have err' : (𝔼 z, m z-y z) ≤ a^2/32 := by
    rw [expect_sub_distrib]
    exact err
  refine ⟨Λ,?_,?_,?_⟩
  · have bound : (Λ.card:ℝ)*(r/2)^2 ≤ 256 :=
      (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _)).trans count
    nlinarith only [bound]
  · intro χ hχ
    have amp := original_bohr_generators_remain_observable m y (fun z => (order z).2) ap a1 err' χ hχ
    linarith
  · intro t localized
    exact genuine_weighted_bohr_in_original_four_differences (S.image Prod.fst) y
      (fun _ hx => restricted_mark_marginal_support w S hx)
      (fun z => ⟨(order z).1,capY z⟩) ap a1 rfl t localized

end E138Regularity.PhysicalProbeSampling
