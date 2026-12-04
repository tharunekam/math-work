import RankFiveBoxBinding
import RankFiveBoxTransfer

noncomputable section
open scoped BigOperators
namespace WastlundRankFiveBoxBinding

open WastlundRankFiveBoxRecurrence WastlundRankFiveBoxArithmetic
open WastlundRankFiveBoxData WastlundRankFiveBoxTransfer

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def slice (x y : ℂ) (k : Dim) : ℂ :=
  ∑ i : Dim, x^i.val * ∑ j : Dim, y^j.val * (lookup raw i j k : ℂ)

def normalizedTable (x y u : ℂ) : ℂ :=
  pair (lookup raw : Source) (fun i => x^i.val) (fun j => y^j.val) (fun k => u^k.val)

theorem sum_slices (x y u : ℂ) :
    normalizedTable x y u = ∑ k : Dim, u^k.val * slice x y k := by
  unfold normalizedTable pair slice
  calc
    _ = ∑ i : Dim, x^i.val * ∑ k : Dim, u^k.val * ∑ j : Dim, y^j.val * (lookup raw i j k : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem shift0 (x y : ℂ) : slice x y 0 = g0 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g0, Fin.sum_univ_succ]
  ring

theorem shift1 (x y : ℂ) : slice x y 1 = g1 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g1, Fin.sum_univ_succ]
  ring

theorem shift2 (x y : ℂ) : slice x y 2 = g2 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g2, Fin.sum_univ_succ]
  ring

theorem shift3 (x y : ℂ) : slice x y 3 = g3 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g3, Fin.sum_univ_succ]
  ring

theorem shift4 (x y : ℂ) : slice x y 4 = g4 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g4, Fin.sum_univ_succ]
  ring

theorem shift5 (x y : ℂ) : slice x y 5 = g5 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g5, Fin.sum_univ_succ]
  ring

theorem shift6 (x y : ℂ) : slice x y 6 = g6 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g6, Fin.sum_univ_succ]
  ring

theorem shift7 (x y : ℂ) : slice x y 7 = g7 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g7, Fin.sum_univ_succ]
  ring

theorem shift8 (x y : ℂ) : slice x y 8 = g8 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g8, Fin.sum_univ_succ]
  ring

theorem shift9 (x y : ℂ) : slice x y 9 = g9 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g9, Fin.sum_univ_succ]
  ring

theorem shift10 (x y : ℂ) : slice x y 10 = g10 (x+5) (y+5) := by
  norm_num [slice, lookup, raw, g10, Fin.sum_univ_succ]
  ring

theorem shifted (x y u : ℂ) : normalizedTable x y u = normalized (x+5) (y+5) u := by
  rw [sum_slices]
  norm_num only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, shift0, shift1, shift2, shift3, shift4, shift5, shift6, shift7, shift8, shift9, shift10, normalized]
  ring

theorem forward_table (x y u : ℂ) :
    5^10 * forwardNumerator (x+5) (y+5) ((x+5)*(y+5)*u/5) =
      horizon (y+5) * ((x+5)*(y+5))^5 * normalizedTable x y u := by
  rw [elimination, shifted]
  linear_combination horizon (y+5) * normalized_eq (x+5) (y+5) u

end WastlundRankFiveBoxBinding
