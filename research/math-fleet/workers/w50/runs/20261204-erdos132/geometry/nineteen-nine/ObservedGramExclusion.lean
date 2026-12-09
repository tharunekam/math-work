import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.ObservedGramExclusion

open Erdos132.PlanarGram Erdos132.PatternRestriction
open scoped BigOperators

/-- Replacing an unused zero label preserves every nonzero label and injectivity. -/
theorem nonzero_replacement {k : Nat} (x : Fin k → ℝ)
    (injective : Function.Injective x) :
    ∃ y : Fin k → ℝ, Function.Injective y ∧ (∀ i, y i ≠ 0) ∧
      ∀ i, x i ≠ 0 → y i = x i := by
  classical
  let bound : ℝ := 1 + ∑ i : Fin k, |x i|
  have positive : 0 < bound := by
    have total : 0 ≤ ∑ i : Fin k, |x i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
    dsimp [bound]
    linarith
  have below (i : Fin k) : x i < bound := by
    have contribution : |x i| ≤ ∑ j : Fin k, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    have own := le_abs_self (x i)
    dsimp [bound]
    linarith
  let y (i : Fin k) : ℝ := if x i = 0 then bound else x i
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i j equal
    by_cases hi : x i = 0
    · by_cases hj : x j = 0
      · exact injective (hi.trans hj.symm)
      · simp only [y, if_pos hi, if_neg hj] at equal
        exact False.elim ((ne_of_gt (below j)) equal)
    · by_cases hj : x j = 0
      · simp only [y, if_neg hi, if_pos hj] at equal
        exact False.elim ((ne_of_gt (below i)) equal.symm)
      · simp only [y, if_neg hi, if_neg hj] at equal
        exact injective equal
  · intro i
    by_cases hi : x i = 0
    · simpa only [y, if_pos hi] using ne_of_gt positive
    · simpa only [y, if_neg hi] using hi
  · intro i nonzero
    simp only [y, if_neg nonzero]

/-- A checked Gram certificate excludes distinct physical sites even when
the ambient padded palette includes unused labels. -/
theorem excludes {n k : Nat} [NeZero n] [NeZero k] (width : k ≤ 8)
    (certificate : Erdos132.ReflectedPattern.Certificate)
    (checked : Erdos132.ReflectedPattern.checked n k certificate = true) :
    ¬ Realizable (Erdos132.ReflectedPattern.colour (n := n) (k := k) certificate.word) := by
  rintro ⟨p, x, hp, hx, edges⟩
  obtain ⟨y, hy, nonzero, fixed⟩ := nonzero_replacement x hx
  apply Erdos132.ReflectedPattern.excludes width certificate checked p y hy nonzero
  intro i j ordered
  have observed : x (Erdos132.ReflectedPattern.colour certificate.word i j) ≠ 0 := by
    rw [← edges i j ordered]
    change dist (p i) (p j) ^ 2 ≠ 0
    exact pow_ne_zero 2 (dist_ne_zero.mpr (hp.ne ordered.ne))
  rw [fixed _ observed]
  exact edges i j ordered

end Erdos132.ObservedGramExclusion

#print axioms Erdos132.ObservedGramExclusion.nonzero_replacement
#print axioms Erdos132.ObservedGramExclusion.excludes
