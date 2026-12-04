module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite interval obstruction for the translation slice of Erdős 120.
The intervals may overlap. Their total widths are counted with multiplicity. -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos120Research

/-- If holes hit every translate in an interval at one nonnegative dilation, then
the pairwise differences of hole intervals and scaled pattern intervals must
cover the entire translation interval. -/
theorem translation_length_le {k m : ℕ} {s L R : ℝ} (hs : 0 ≤ s)
    (u v : Fin k → ℝ) (l r : Fin m → ℝ) (huv : ∀ i, u i ≤ v i) (hlr : ∀ j, l j ≤ r j)
    (hit : ∀ b ∈ Icc L R, ∃ i j x, x ∈ Icc (u i) (v i) ∧ s*x + b ∈ Icc (l j) (r j)) :
    R - L ≤ (k : ℝ) * (∑ j, (r j - l j)) + (m : ℝ) * s * (∑ i, (v i - u i)) := by
  let D (i : Fin k) (j : Fin m) : Set ℝ := Icc (l j - s * v i) (r j - s * u i)
  have cover : Icc L R ⊆ ⋃ i, ⋃ j, D i j := by
    intro b hb
    obtain ⟨i, j, x, hx, hxb⟩ := hit b hb
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.2 hs, hxb.1],
      by linarith [mul_le_mul_of_nonneg_left hx.1 hs, hxb.2]⟩
  have widths (i : Fin k) (j : Fin m) :
      0 ≤ (r j - l j) + s * (v i - u i) :=
    add_nonneg (sub_nonneg.mpr (hlr j)) (mul_nonneg hs (sub_nonneg.mpr (huv i)))
  have bound : ENNReal.ofReal (R-L) ≤
      ENNReal.ofReal (∑ i, ∑ j, ((r j - l j) + s * (v i - u i))) := by
    calc
      ENNReal.ofReal (R-L) = volume (Icc L R) := Real.volume_Icc.symm
      _ ≤ volume (⋃ i, ⋃ j, D i j) := measure_mono cover
      _ ≤ ∑ i, volume (⋃ j, D i j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ∑ j, volume (D i j) :=
        Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => widths i j))]
        apply Finset.sum_congr rfl
        intro i _
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => widths i j)]
        apply Finset.sum_congr rfl
        intro j _
        change volume (Icc (l j - s * v i) (r j - s * u i)) = _
        rw [Real.volume_Icc]
        congr 1
        ring
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => widths i j)).mp bound
  calc
    R-L ≤ ∑ i, ∑ j, ((r j - l j) + s * (v i - u i)) := hreal
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- A decreasing sequence needs only N singleton intervals and a single interval
for its tail. This yields a necessary lower bound on the interval complexity of
any collection of holes which hits every translate at the indicated scale. -/
theorem null_sequence_interval_cost {m : ℕ} {s L R : ℝ} (hs : 0 ≤ s)
    (x : ℕ → ℝ) (hx : Antitone x) (hx0 : ∀ n, 0 ≤ x n)
    (l r : Fin m → ℝ) (hlr : ∀ j, l j ≤ r j)
    (hit : ∀ b ∈ Icc L R, ∃ n j, s * x n + b ∈ Icc (l j) (r j)) (N : ℕ) :
    R - L ≤ ((N : ℝ) + 1) * (∑ j, (r j - l j)) + (m : ℝ) * s * x N := by
  let u : Fin (N+1) → ℝ := Fin.cases 0 (fun i : Fin N => x i)
  let v : Fin (N+1) → ℝ := Fin.cases (x N) (fun i : Fin N => x i)
  have huv (i : Fin (N+1)) : u i ≤ v i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx0 N
    · exact le_rfl
  have cover (b : ℝ) (hb : b ∈ Icc L R) :
      ∃ i j t, t ∈ Icc (u i) (v i) ∧ s*t+b ∈ Icc (l j) (r j) := by
    obtain ⟨n, j, hj⟩ := hit b hb
    by_cases hn : n < N
    · exact ⟨(⟨n,hn⟩ : Fin N).succ, j, x n, ⟨le_rfl, le_rfl⟩, hj⟩
    · exact ⟨0, j, x n, ⟨hx0 n, hx (Nat.le_of_not_gt hn)⟩, hj⟩
  have hwidth : ∑ i, (v i - u i) = x N := by
    rw [Fin.sum_univ_succ]
    simp [u, v]
  simpa only [hwidth, Nat.cast_add, Nat.cast_one] using
    translation_length_le hs u v l r huv hlr cover

end Erdos120Research

#print axioms Erdos120Research.translation_length_le

#print axioms Erdos120Research.null_sequence_interval_cost
