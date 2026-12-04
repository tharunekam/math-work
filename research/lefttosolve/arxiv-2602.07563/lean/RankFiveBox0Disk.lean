import RankFiveBox0
import RankFiveBox0Basis

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox0Disk

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

open WastlundRankFiveBox0Basis

theorem disk (x y : ℝ) (hxl : 0 ≤ x) (hxh : x ≤ 1) (hyl : 0 ≤ y) (hyh : y ≤ 1)
    (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    pair (lookup raw : Source) (fun i => (x:ℂ)^i.val) (fun i => (y:ℂ)^i.val)
      (fun i => u^i.val) ≠ 0 := by
  obtain ⟨w,hw,hv⟩ := chart hu 2 3 (by norm_num) (by norm_num)
  have hvc : u * (25*((3:ℂ)+2*w)) = 26*((2:ℂ)+3*w) := by
    norm_num at hv ⊢ <;> exact hv
  obtain ⟨hX,hXP⟩ := bounded_ok (show (0:ℝ)<1 by norm_num) hxl hxh
  obtain ⟨hY,hYP⟩ := bounded_ok (show (0:ℝ)<1 by norm_num) hyl hyh
  have hn := concrete_ne_zero WastlundRankFiveBox0.certified (bounded 0 1 x)
    (bounded 0 1 y) hX hY hXP hYP hw
  have he (i : Dim) : pull w0 (fun t : Spec => w^t.val) i =
      (multiplier w * (25*((3:ℂ)+2*w))^10)*u^i.val := by
    rw [w_basis, homogenized _ _ _ hvc i, mul_assoc]
  rw [funext (x_basis x), funext (y_basis y), funext he, scaled_pair] at hn
  intro hz
  apply hn
  rw [hz,mul_zero]

end WastlundRankFiveBox0Disk
