import Q3Certificate

/-!
# Without-replacement bound for the actual nine-test certificate

This estimate uses the very same integer Gram entries as the kernel-checked
local numerator. It holds for any list of transverse states at an oriented edge.
-/

open Finset
open scoped BigOperators Classical

namespace MathFleet.W58.Q3Certificate

variable {ι : Type*} [Fintype ι]

private theorem rankOneSum (w : ℤ) (u : ι → ℤ) :
    (∑ i : ι, ∑ j : ι, w * u i * u j) = w * (∑ i : ι, u i) ^ 2 := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
  ring

theorem gramSum_nonneg (t : Fin 2) (s : ι → Fin 8) :
    0 ≤ ∑ i : ι, ∑ j : ι, gram t.val (s i).val (s j).val := by
  by_cases h : t.val = 0
  · simp only [gram, h, if_true, Finset.sum_add_distrib]
    repeat' rw [rankOneSum]
    positivity
  · simp only [gram, h, if_false, Finset.sum_add_distrib]
    repeat' rw [rankOneSum]
    positivity

theorem gramSum_erase_lower [DecidableEq ι] (t : Fin 2) (s : ι → Fin 8) :
    -((Fintype.card ι : ℤ) * 11886) ≤
      ∑ i : ι, ∑ j ∈ (univ.erase i), gram t.val (s i).val (s j).val := by
  let g := fun i j => gram t.val (s i).val (s j).val
  have hsum : (∑ i : ι, ∑ j ∈ (univ.erase i), g i j) + (∑ i : ι, g i i) =
      ∑ i : ι, ∑ j : ι, g i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => sum_erase_add (s := (univ : Finset ι)) (g i) (mem_univ i))
  have hcap := sum_le_sum (s := (univ : Finset ι)) (fun i _ => diagonal_cap t (s i))
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcap
  dsimp only [g] at hsum
  linarith only [hsum, hcap, gramSum_nonneg t s]

end MathFleet.W58.Q3Certificate

#print axioms MathFleet.W58.Q3Certificate.gramSum_nonneg
#print axioms MathFleet.W58.Q3Certificate.gramSum_erase_lower
