import Mathlib

/-!
# Sampling two distinct directions at a rooted cube flag

The ordered sum excludes the diagonal. Its negative part is bounded by the
entire diagonal energy, independently of the empirical mean.
-/

open Finset
open scoped BigOperators

namespace MathFleet.W58.DistinctDirections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem distinct_pair_identity (a : ι → ℝ) :
    (∑ i : ι, ∑ j ∈ (univ.erase i), a i * a j) =
      (∑ i : ι, a i) ^ 2 - ∑ i : ι, (a i) ^ 2 := by
  have row (i : ι) : (∑ j ∈ (univ.erase i), a i * a j) + (a i) ^ 2 =
      ∑ j : ι, a i * a j := by
    simpa only [pow_two] using
      (sum_erase_add (s := (univ : Finset ι)) (fun j => a i * a j) (mem_univ i))
  apply eq_sub_of_add_eq
  rw [← sum_add_distrib]
  simp_rw [row]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]

theorem distinct_pair_lower (a : ι → ℝ) (K : ℝ) (h : ∀ i, (a i) ^ 2 ≤ K) :
    -((Fintype.card ι : ℝ) * K) ≤ ∑ i : ι, ∑ j ∈ (univ.erase i), a i * a j := by
  have hdiag := Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ => h i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hdiag
  rw [distinct_pair_identity]
  linarith only [sq_nonneg (∑ i : ι, a i), hdiag]

/-- The diagonal estimate for a whole positive semidefinite kernel can be
sharper than summing separate suprema for its rank-one summands. -/
theorem kernel_lower (g : ι → ι → ℝ) (K : ℝ)
    (htotal : 0 ≤ ∑ i : ι, ∑ j : ι, g i j) (hdiag : ∀ i, g i i ≤ K) :
    -((Fintype.card ι : ℝ) * K) ≤ ∑ i : ι, ∑ j ∈ (univ.erase i), g i j := by
  have hsum : (∑ i : ι, ∑ j ∈ (univ.erase i), g i j) + (∑ i : ι, g i i) =
      ∑ i : ι, ∑ j : ι, g i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => sum_erase_add (s := (univ : Finset ι)) (g i) (mem_univ i))
  have hcap := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hdiag i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcap
  linarith only [hsum, htotal, hcap]

omit [DecidableEq ι] in
/-- A nonnegative weighted sum of rank-one flag kernels has nonnegative total
for any list of sampled directions, including lists with repeated states. -/
theorem gram_total_nonneg {L : Type*} [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (f : L → ι → ℝ) : 0 ≤ ∑ i : ι, ∑ j : ι, ∑ l : L, w l * f l i * f l j := by
  calc
    0 ≤ ∑ l : L, w l * (∑ i : ι, f l i) ^ 2 :=
      sum_nonneg (fun l _ => mul_nonneg (hw l) (sq_nonneg _))
    _ = ∑ i : ι, ∑ j : ι, ∑ l : L, w l * f l i * f l j := by
      simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum, ← mul_assoc]
      calc
        _ = ∑ i : ι, ∑ l : L, ∑ j : ι, w l * f l i * f l j := Finset.sum_comm
        _ = _ := sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem density_lt_five_eighths {n ρ : ℝ} (hn : 240 ≤ n)
    (h : ρ ≤ 31 / 50 + 5943 / (5000 * (n - 2))) : ρ < 5 / 8 := by
  have hp : 0 < 5000 * (n - 2) := by linarith
  have hr : 5943 / (5000 * (n - 2)) < (1 / 200 : ℝ) :=
    (div_lt_iff₀ hp).mpr (by linarith only [hn])
  linarith only [h, hr]

end MathFleet.W58.DistinctDirections

#print axioms MathFleet.W58.DistinctDirections.distinct_pair_identity
#print axioms MathFleet.W58.DistinctDirections.distinct_pair_lower

#print axioms MathFleet.W58.DistinctDirections.kernel_lower
#print axioms MathFleet.W58.DistinctDirections.gram_total_nonneg

#print axioms MathFleet.W58.DistinctDirections.density_lt_five_eighths
