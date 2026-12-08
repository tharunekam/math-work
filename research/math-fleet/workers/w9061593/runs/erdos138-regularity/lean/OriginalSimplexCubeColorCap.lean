import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

/-- Keep the independent simplex consisting of the base point and its original one-direction
neighbors inside the TRUE cube. Extra vertices cost at most one in absolute value. -/
theorem actual_simplex_cube_bound {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] [Fintype G] (F : G → ℝ) (bounded : ∀ x, |F x| ≤ 1) :
    |∑ x : G, ∑ h : I → G, ∏ J : Finset I, F (x + ∑ j ∈ J, h j)| ≤
      (∑ y, |F y|)^(Fintype.card I+1) := by
  classical
  let singles : Finset (Finset I) := univ.image fun i : I => {i}
  have none : (∅ : Finset I) ∉ singles := by simp [singles]
  have injective : Function.Injective (fun i : I => ({i} : Finset I)) :=
    fun _ _ eq => Finset.singleton_inj.mp eq
  have star (x : G) (h : I → G) :
      |∏ J : Finset I, F (x + ∑ j ∈ J, h j)| ≤ |F x| * ∏ i, |F (x + h i)| := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ J ∈ insert ∅ singles, |F (x + ∑ j ∈ J, h j)| :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _) (fun _ _ => abs_nonneg _)
          (fun J _ _ => bounded _)
      _ = _ := by
        rw [Finset.prod_insert none]
        dsimp only [singles]
        rw [Finset.prod_image injective.injOn]
        simp
  have shift (x : G) : (∑ y : G, |F (x+y)|) = ∑ y : G, |F y| :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => |F y|)
  have separate (x : G) : (∑ h : I → G, ∏ i, |F (x+h i)|) = (∑ y, |F y|)^(Fintype.card I) := calc
    _ = ∏ _i : I, ∑ y : G, |F (x+y)| := (Fintype.prod_sum (fun (_i : I) (y : G) => |F (x+y)|)).symm
    _ = _ := by simp [shift]
  have withBase (x : G) : (∑ h : I → G, |F x| * ∏ i, |F (x+h i)|) =
      |F x| * (∑ y, |F y|)^(Fintype.card I) := by rw [← Finset.mul_sum, separate]
  calc
    _ ≤ ∑ x : G, |∑ h : I → G, ∏ J : Finset I, F (x + ∑ j ∈ J, h j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : G, ∑ h : I → G, |∏ J : Finset I, F (x + ∑ j ∈ J, h j)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : G, ∑ h : I → G, |F x| * ∏ i, |F (x+h i)| :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => star x h
    _ = _ := by simp_rw [withBase]; rw [← Finset.sum_mul, pow_succ]; ring

noncomputable def physicalBalanced {G : Type*} [DecidableEq G] (I R : Finset G) (δ : ℝ) (x : G) : ℝ :=
  if x ∈ I then (if x ∈ R then 1 else 0) - δ else 0

/-- Exact total absolute balance of all the original physical colors, with zeros off the interval. -/
theorem original_two_color_absolute_mass {G : Type*} [Fintype G] [DecidableEq G]
    (I R : Finset G) (inside : R ⊆ I) (δ : ℝ) (low : 0 ≤ δ) (high : δ ≤ 1)
    (density : (R.card : ℝ) = δ * I.card) :
    ∑ x, |physicalBalanced I R δ x| = 2 * (I.card : ℝ) * δ * (1-δ) := by
  classical
  have point (x : G) : |physicalBalanced I R δ x| =
      (if x ∈ R then 1-δ else 0) + (if x ∈ I \ R then δ else 0) := by
    by_cases hr : x ∈ R
    · simp [physicalBalanced, hr, inside hr, abs_of_nonneg (sub_nonneg.mpr high)]
    · by_cases hi : x ∈ I
      · simp [physicalBalanced, hr, hi, abs_of_nonneg low]
      · simp [physicalBalanced, hr, hi]
  have mass (S : Finset G) (c : ℝ) : (∑ x, if x ∈ S then c else 0) = S.card*c := by
    rw [← Finset.sum_filter]
    simp
  have size : ((I \ R).card : ℝ) + R.card = I.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card inside
  simp_rw [point]
  rw [Finset.sum_add_distrib, mass, mass]
  have rest : ((I \ R).card : ℝ) = I.card - δ * I.card := by linarith only [size,density]
  rw [rest,density]
  ring

/-- The exact host-color obstruction forced by any certified large signed original cube. -/
theorem actual_large_cube_requires_color_mass {J G : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup G] [Fintype G] [DecidableEq G] (I R : Finset G) (inside : R ⊆ I)
    {δ C : ℝ} (low : 0 ≤ δ) (high : δ ≤ 1) (density : (R.card : ℝ) = δ * I.card)
    (large : C ≤ ∑ x : G, ∑ h : J → G, ∏ S : Finset J, physicalBalanced I R δ (x + ∑ j ∈ S, h j)) :
    C ≤ (2 * (I.card : ℝ) * δ * (1-δ))^(Fintype.card J+1) := by
  have bounded (x : G) : |physicalBalanced I R δ x| ≤ 1 := by
    by_cases hi : x ∈ I
    · by_cases hr : x ∈ R
      · rw [physicalBalanced,if_pos hi,if_pos hr,abs_of_nonneg (sub_nonneg.mpr high)]
        linarith
      · simpa [physicalBalanced,hi,hr,abs_of_nonneg low] using high
    · simp [physicalBalanced,hi]
  have bound := actual_simplex_cube_bound (I := J) (physicalBalanced I R δ) bounded
  rw [original_two_color_absolute_mass I R inside δ low high density] at bound
  exact large.trans ((le_abs_self _).trans bound)

end E138Regularity.GowersIndicatorTransfer
