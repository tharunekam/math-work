import RankFiveBox2
import RankFiveBox2Basis

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox2Disk

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

open WastlundRankFiveBox2Basis

theorem disk (x y : ℝ) (hxl : 1 ≤ x) (hxh : x ≤ 4) (hyl : 1 ≤ y) (hyh : y ≤ 4)
    (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    pair (lookup raw : Source) (fun i => (x:ℂ)^i.val) (fun i => (y:ℂ)^i.val)
      (fun i => u^i.val) ≠ 0 := by
  obtain ⟨w,hw,hv⟩ := chart hu 1 2 (by norm_num) (by norm_num)
  have hvc : u * (25*((2:ℂ)+1*w)) = 26*((1:ℂ)+2*w) := by
    norm_num at hv ⊢ <;> exact hv
  obtain ⟨hX,hXP⟩ := bounded_ok (show (1:ℝ)<4 by norm_num) hxl hxh
  obtain ⟨hY,hYP⟩ := bounded_ok (show (1:ℝ)<4 by norm_num) hyl hyh
  have hn := concrete_ne_zero WastlundRankFiveBox2.certified (bounded 1 4 x)
    (bounded 1 4 y) hX hY hXP hYP hw
  have he (i : Dim) : pull w2 (fun t : Spec => w^t.val) i =
      (multiplier w * (25*((2:ℂ)+1*w))^10)*u^i.val := by
    rw [w_basis, homogenized _ _ _ hvc i, mul_assoc]
  rw [funext (x_basis x), funext (y_basis y), funext he, scaled_pair] at hn
  intro hz
  apply hn
  rw [hz,mul_zero]

end WastlundRankFiveBox2Disk
