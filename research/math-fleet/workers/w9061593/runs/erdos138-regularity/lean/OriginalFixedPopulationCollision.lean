import OriginalFixedPopulationProduct
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

open Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

/-- The usual birthday bound for a finite population, with all denominators cleared and
with the case of more draws than available labels included. -/
theorem falling_factorial_collision_bound (n r : ℕ) :
    n * n^r ≤ n * n.descFactorial r + r.choose 2 * n^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let d := n.descFactorial r
    have truncation : n ≤ (n-r)+r := by omega
    have below : d ≤ n^r := Nat.descFactorial_le_pow n r
    have count : (r+1).choose 2 = r + r.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' r 1
    calc
      _ = n * (n * n^r) := by rw [pow_succ]; ring
      _ ≤ n * (n*d + r.choose 2*n^r) := Nat.mul_le_mul_left n ih
      _ = n*n*d + n*(r.choose 2*n^r) := by ring
      _ ≤ n*((n-r)+r)*d + n*(r.choose 2*n^r) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.mul_le_mul_left n truncation)) _
      _ = n*((n-r)*d) + r*n*d + n*(r.choose 2*n^r) := by ring
      _ ≤ n*((n-r)*d) + r*n*n^r + n*(r.choose 2*n^r) := by
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (r*n) below) _) _
      _ = _ := by rw [Nat.descFactorial_succ, count, pow_succ]; dsimp [d]; ring

theorem distinct_label_draws_card {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X] :
    (distinctLabelDraws K X).card = (Fintype.card X).descFactorial (Fintype.card K) := by
  classical
  let e : (↥(distinctLabelDraws K X)) ≃ (K ↪ X) := {
    toFun := fun f => ⟨f.1, by simpa [distinctLabelDraws] using f.2⟩
    invFun := fun f => ⟨f, by simpa [distinctLabelDraws] using f.injective⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => DFunLike.ext _ _ (fun _ => rfl) }
  calc
    _ = Fintype.card (↥(distinctLabelDraws K X)) := (Fintype.card_coe _).symm
    _ = Fintype.card (K ↪ X) := Fintype.card_congr e
    _ = _ := Fintype.card_embedding_eq

theorem repeated_label_draws_bound {K X : Type*} [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] :
    Fintype.card X * (distinctLabelDraws K X)ᶜ.card ≤
      (Fintype.card K).choose 2 * Fintype.card (K → X) := by
  classical
  let S := distinctLabelDraws K X
  have raw := falling_factorial_collision_bound (Fintype.card X) (Fintype.card K)
  rw [← distinct_label_draws_card (K := K) (X := X), ← Fintype.card_fun] at raw
  have total : Fintype.card X * Sᶜ.card + Fintype.card X * S.card =
      Fintype.card X * Fintype.card (K → X) := by
    rw [← Nat.mul_add, Finset.card_compl_add_card]
  change Fintype.card X * Sᶜ.card ≤ _
  change _ ≤ Fintype.card X * S.card + _ at raw
  omega

/-- A uniform sample of r distinct labels from a fixed bounded centered population of size n
has centered-product expectation of modulus at most r(r−1)/n whenever distinct draws exist.
The sum on the left and cardinality on the right are both zero when there is no such draw. -/
theorem without_replacement_centered_moment {K X : Type*} [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X] (v : X → ℝ)
    (bounded : ∀ i, |v i| ≤ 1) (centered : ∑ i, v i = 0) :
    (Fintype.card X : ℝ) * |∑ f ∈ distinctLabelDraws K X, ∏ i, v (f i)| ≤
      2 * ((distinctLabelDraws K X).card : ℝ) * (Fintype.card K).choose 2 := by
  classical
  let S := distinctLabelDraws K X
  have num := without_replacement_product_numerator v bounded centered (K := K)
  have collision : (Fintype.card X : ℝ) * Sᶜ.card ≤
      (((Fintype.card K).choose 2 : ℕ) : ℝ) * Fintype.card (K → X) := by
    exact_mod_cast repeated_label_draws_bound (K := K) (X := X)
  have positive : 0 < (Fintype.card (K → X) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_of_pos_left positive).mp
  change (Fintype.card (K → X) : ℝ) * ((Fintype.card X : ℝ) * |∑ f ∈ S, ∏ i, v (f i)|) ≤ _
  calc
    _ = (Fintype.card X : ℝ) * ((Fintype.card (K → X) : ℝ) * |∑ f ∈ S, ∏ i, v (f i)|) := by ring
    _ ≤ (Fintype.card X : ℝ) * (2 * (S.card : ℝ) * Sᶜ.card) :=
      mul_le_mul_of_nonneg_left num (by positivity)
    _ = (2 * (S.card : ℝ)) * ((Fintype.card X : ℝ) * Sᶜ.card) := by ring
    _ ≤ (2 * (S.card : ℝ)) * ((((Fintype.card K).choose 2 : ℕ) : ℝ) * Fintype.card (K → X)) :=
      mul_le_mul_of_nonneg_left collision (by positivity)
    _ = _ := by ring

end E138Regularity.GowersIndicatorTransfer
