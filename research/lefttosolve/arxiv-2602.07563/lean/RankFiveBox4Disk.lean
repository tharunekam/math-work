import RankFiveBox4
import RankFiveBox4Basis

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox4Disk

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

open WastlundRankFiveBox4Basis

theorem disk (x y : ℝ) (hxl : 4 ≤ x) (hyl : 4 ≤ y)
    (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    pair (lookup raw : Source) (fun i => (x:ℂ)^i.val) (fun i => (y:ℂ)^i.val)
      (fun i => u^i.val) ≠ 0 := by
  obtain ⟨w,hw,hv⟩ := chart hu 1 2 (by norm_num) (by norm_num)
  have hvc : u * (25*((2:ℂ)+1*w)) = 26*((1:ℂ)+2*w) := by
    norm_num at hv ⊢ <;> exact hv
  obtain ⟨hX,hXP⟩ := unbounded_ok hxl
  obtain ⟨hY,hYP⟩ := unbounded_ok hyl
  have hn := concrete_ne_zero WastlundRankFiveBox4.certified (unbounded 4 x)
    (unbounded 4 y) hX hY hXP hYP hw
  have he (i : Dim) : pull w4 (fun t : Spec => w^t.val) i =
      (multiplier w * (25*((2:ℂ)+1*w))^10)*u^i.val := by
    rw [w_basis, homogenized _ _ _ hvc i, mul_assoc]
  rw [funext (x_basis x), funext (y_basis y), funext he, scaled_pair] at hn
  intro hz
  apply hn
  rw [hz,mul_zero]

end WastlundRankFiveBox4Disk
