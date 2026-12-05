import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
An exact finite certificate for a nonuniform puncture of a Singer ruler.
The construction has six marks and span 17, while every six-mark circular
crop of every unit dilation of its nine-mark parent has span at least 21.
This file proves a finite instance only; it does not establish the uniform
puncture budget or the asymptotic statement of Erdos30.erdos_30.
-/

namespace W38.SingerCompression

open scoped BigOperators

def singer : Fin 9 → ℕ := ![0, 4, 11, 17, 20, 48, 50, 58, 72]
def output : Fin 6 → ℕ := ![0, 4, 6, 9, 16, 17]
def retained : Fin 6 → Fin 9 := ![0, 1, 3, 4, 6, 8]
def deleted : Fin 3 → Fin 9 := ![2, 5, 7]
def shifts : Fin 6 → ℕ := ![0, 0, 11, 11, 34, 55]
def originalGaps : Fin 9 → ℕ := ![4, 7, 6, 3, 28, 2, 8, 14, 1]
def mergedGaps : Fin 3 → ℕ := ![13, 30, 22]
def replacements : Fin 3 → ℕ := ![2, 7, 1]
def newGaps : Fin 6 → ℕ := ![4, 2, 3, 7, 1, 1]

def cyclicDifference (i j : Fin 9) : ℕ :=
  (singer i + 73 - singer j) % 73

set_option maxRecDepth 4096 in
theorem singer_cyclic_difference_unique :
    ∀ i j u v : Fin 9,
      i ≠ j → u ≠ v → cyclicDifference i j = cyclicDifference u v →
      i = u ∧ j = v := by decide

theorem singer_cyclic_difference_complete :
    ∀ a : Fin 73, a ≠ 0 → ∃ i j : Fin 9,
      i ≠ j ∧ cyclicDifference i j = a.val := by decide

theorem singer_strictMono : StrictMono singer := by decide

theorem retained_deleted_partition :
    ∀ i : Fin 9, (∃ j : Fin 6, retained j = i) ↔
      ¬ ∃ j : Fin 3, deleted j = i := by decide

theorem deletions_nonadjacent :
    ∀ i j : Fin 3, i ≠ j →
      ((deleted i).val + 1) % 9 ≠ (deleted j).val := by decide

theorem exact_position_map :
    ∀ i : Fin 6, singer (retained i) = output i + shifts i := by decide

theorem exact_merged_gaps :
    mergedGaps 0 = originalGaps 1 + originalGaps 2 ∧
    mergedGaps 1 = originalGaps 4 + originalGaps 5 ∧
    mergedGaps 2 = originalGaps 6 + originalGaps 7 := by decide

theorem replacement_bounds :
    ∀ i : Fin 3, 1 ≤ replacements i ∧ replacements i ≤ mergedGaps i := by decide

theorem exact_new_gaps :
    newGaps 0 = originalGaps 0 ∧ newGaps 1 = replacements 0 ∧
    newGaps 2 = originalGaps 3 ∧ newGaps 3 = replacements 1 ∧
    newGaps 4 = replacements 2 ∧ newGaps 5 = originalGaps 8 := by decide

theorem output_gap_identity :
    ∀ i : Fin 5, output i.succ = output i.castSucc + newGaps i.castSucc := by decide

theorem output_strictMono : StrictMono output := by decide

theorem output_sum_unique :
    ∀ i j u v : Fin 6,
      i ≤ j → u ≤ v → output i + output j = output u + output v →
      i = u ∧ j = v := by decide

def outputDifferences : Finset ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin 6 × Fin 6 => p.2 < p.1)).image
      (fun p => output p.1 - output p.2)

theorem output_differences_exact :
    outputDifferences = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17} := by decide

theorem exact_compression_lengths :
    (∑ i, mergedGaps i) = 65 ∧ (∑ i, replacements i) = 10 ∧
    (∑ i, newGaps i) = 18 ∧ output 5 - output 0 = 17 := by decide

theorem exact_repair_budget :
    (10 : ℚ) - 65 + 2 * 3 * 73 / 9 = -19 / 3 := by norm_num

def dilated (u : Fin 72) (i : Fin 9) : ℕ :=
  ((u.val + 1) * singer i) % 73

def window20 (u : Fin 72) (i : Fin 9) : Finset (Fin 9) :=
  Finset.univ.filter fun j => (dilated u j + 73 - dilated u i) % 73 ≤ 20

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem every_unit_dilation_window_cap :
    ∀ u : Fin 72, ∀ i : Fin 9, (window20 u i).card ≤ 5 := by decide

theorem no_six_mark_window
    (u : Fin 72) (i : Fin 9) (f : Fin 6 → Fin 9)
    (hf : Function.Injective f) :
    ¬ ∀ j, (dilated u (f j) + 73 - dilated u i) % 73 ≤ 20 := by
  intro hw
  have hs : Finset.univ.image f ⊆ window20 u i := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw j⟩
  have hc : 6 ≤ 5 := calc
    6 = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf]
      decide
    _ ≤ (window20 u i).card := Finset.card_le_card hs
    _ ≤ 5 := every_unit_dilation_window_cap u i
  exact Nat.not_succ_le_self 5 hc

end W38.SingerCompression
