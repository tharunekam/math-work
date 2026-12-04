import RankFiveDirectModel
import RankFiveBoxTransfer

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveDirect

open WastlundRankFiveBoxArithmetic WastlundRankFiveBoxData WastlundRankFiveBoxTransfer

theorem sum_horner (v : ℂ) (a : Dim → ℂ) :
    (∑ i, v^i.val*a i) = horner v a := by
  have f3 : ((2 : Fin 10).succ : Dim) = 3 := by decide
  have f4 : ((2 : Fin 9).succ.succ : Dim) = 4 := by decide
  have f5 : ((2 : Fin 8).succ.succ.succ : Dim) = 5 := by decide
  have f6 : ((2 : Fin 7).succ.succ.succ.succ : Dim) = 6 := by decide
  have f7 : ((2 : Fin 6).succ.succ.succ.succ.succ : Dim) = 7 := by decide
  have f8 : ((2 : Fin 5).succ.succ.succ.succ.succ.succ : Dim) = 8 := by decide
  have f9 : ((2 : Fin 4).succ.succ.succ.succ.succ.succ.succ : Dim) = 9 := by decide
  have f10 : ((2 : Fin 3).succ.succ.succ.succ.succ.succ.succ.succ : Dim) = 10 := by decide
  norm_num [Fin.sum_univ_succ, horner]
  simp only [f3, f4, f5, f6, f7, f8, f9, f10]
  ring

private theorem swap_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) (f : ι → κ → ℂ) :
    (∑ i, x i * ∑ j, y j * f i j) = ∑ j, y j * ∑ i, x i * f i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem value_pair (x y u : ℂ) :
    value (fun a : ℤ => (a : ℂ)) x y u =
      pair (lookup raw : Source) (fun i => x^i.val) (fun j => y^j.val) (fun k => u^k.val) := by
  unfold value pair
  simp_rw [← sum_horner]
  symm
  calc
    _ = ∑ i : Dim, x^i.val * ∑ k : Dim, u^k.val * ∑ j : Dim, y^j.val * (lookup raw i j k : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply swap_sum
    _ = _ := by apply swap_sum

set_option maxHeartbeats 1500000 in
theorem complex_forward (m n z : ℂ) :
    forwardNumerator m n z = WastlundRankFiveBoxRecurrence.forwardNumerator m n z := by
  unfold forwardNumerator WastlundRankFiveBoxRecurrence.forwardNumerator <;> rfl

theorem complex_horizon (n : ℂ) :
    horizon n = WastlundRankFiveBoxRecurrence.horizon n := rfl

theorem forward_table_of_identity
    (identity : ∀ x y t : ℂ, difference x y t = 0) (x y u : ℂ) :
    5^10 * WastlundRankFiveBoxRecurrence.forwardNumerator (x+5) (y+5) ((x+5)*(y+5)*u/5) =
      WastlundRankFiveBoxRecurrence.horizon (y+5) * ((x+5)*(y+5))^5 *
        pair (lookup raw : Source) (fun i => x^i.val) (fun j => y^j.val) (fun k => u^k.val) := by
  let q := (x+5)*(y+5)
  have h := sub_eq_zero.mp (identity x y (u/5))
  change (9765625:ℂ) * forwardNumerator (x+5) (y+5) (q*(u/5)) =
    horizon (y+5) * (q*q*q*q*q) *
    value (fun a : ℤ => (a:ℂ)) x y (5*(u/5)) at h
  have hz : q*(u/5) = (x+5)*(y+5)*u/5 := by dsimp [q]; ring
  have hq : q*q*q*q*q = ((x+5)*(y+5))^5 := by dsimp [q]; ring
  have hu : 5*(u/5) = u := by ring
  rw [complex_forward,complex_horizon,hz,hq,hu,value_pair] at h
  rw [show (5:ℂ)^10 = 9765625 by norm_num]
  exact h

end WastlundRankFiveDirect
