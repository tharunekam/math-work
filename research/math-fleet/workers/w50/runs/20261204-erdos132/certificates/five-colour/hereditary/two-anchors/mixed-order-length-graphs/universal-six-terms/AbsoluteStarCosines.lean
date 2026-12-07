import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import AbsoluteStar

namespace Erdos132.AbsoluteStar
open Real

private theorem sqrt_bracket : (866:ℝ) ≤ 500*√3 ∧ 500*√3 ≤ (867:ℝ) := by
  have w := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  constructor
  · by_contra! h
    have m := mul_pos (show 0<866-500*√(3:ℝ) by linarith) (show 0<866+500*√(3:ℝ) by positivity)
    nlinarith
  · by_contra! h
    have m := mul_pos (show 0<500*√(3:ℝ)-867 by linarith) (show 0<500*√(3:ℝ)+867 by positivity)
    nlinarith

private theorem nearby (t u L H d : ℝ) (anchor : L ≤ 1000*Real.cos u ∧ 1000*Real.cos u ≤ H)
    (close : 1000*|t-u| ≤ d) :
    max (-1000) (L-d) ≤ 1000*Real.cos t ∧ 1000*Real.cos t ≤ min 1000 (H+d) := by
  have gap := abs_le.mp (Real.abs_cos_sub_cos_le t u)
  constructor
  · apply max_le
    · linarith [Real.neg_one_le_cos t]
    · linarith [anchor.1,gap.1]
  · apply le_min
    · linarith [Real.cos_le_one t]
    · linarith [anchor.2,gap.2]

private theorem anchor0 : (1000:ℝ) ≤ 1000*Real.cos ((0:ℝ)*π/6) ∧ 1000*Real.cos ((0:ℝ)*π/6) ≤ (1000:ℝ) := by
  norm_num

private theorem anchor1 : (866:ℝ) ≤ 1000*Real.cos ((1:ℝ)*π/6) ∧ 1000*Real.cos ((1:ℝ)*π/6) ≤ (867:ℝ) := by
  rw [one_mul, Real.cos_pi_div_six]
  constructor <;> linarith [sqrt_bracket.1, sqrt_bracket.2]

private theorem anchor2 : (500:ℝ) ≤ 1000*Real.cos ((2:ℝ)*π/6) ∧ 1000*Real.cos ((2:ℝ)*π/6) ≤ (500:ℝ) := by
  rw [show (2:ℝ)*π/6=π/3 by ring, Real.cos_pi_div_three]
  norm_num

private theorem anchor3 : (0:ℝ) ≤ 1000*Real.cos ((3:ℝ)*π/6) ∧ 1000*Real.cos ((3:ℝ)*π/6) ≤ (0:ℝ) := by
  rw [show (3:ℝ)*π/6=π/2 by ring, Real.cos_pi_div_two]
  norm_num

private theorem anchor4 : (-500:ℝ) ≤ 1000*Real.cos ((4:ℝ)*π/6) ∧ 1000*Real.cos ((4:ℝ)*π/6) ≤ (-500:ℝ) := by
  rw [show (4:ℝ)*π/6=π-π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private theorem anchor5 : (-867:ℝ) ≤ 1000*Real.cos ((5:ℝ)*π/6) ∧ 1000*Real.cos ((5:ℝ)*π/6) ≤ (-866:ℝ) := by
  rw [show (5:ℝ)*π/6=π-π/6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  constructor <;> linarith [sqrt_bracket.1, sqrt_bracket.2]

private theorem anchor6 : (-1000:ℝ) ≤ 1000*Real.cos ((6:ℝ)*π/6) ∧ 1000*Real.cos ((6:ℝ)*π/6) ≤ (-1000:ℝ) := by
  rw [show (6:ℝ)*π/6=π by ring, Real.cos_pi]
  norm_num

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Direct physical soundness of all 60 rational dot-product intervals. -/
theorem physical_cosine_intervals (i : Fin 60) :
    ((interval (i.val:Int)).1 : ℝ) ≤ 1000*Real.cos ((i.val:ℝ)*π/30) ∧
    1000*Real.cos ((i.val:ℝ)*π/30) ≤ ((interval (i.val:Int)).2 : ℝ) := by
  fin_cases i
  · change ((1000:Int):ℝ) ≤ 1000*Real.cos ((0:ℝ)*π/30) ∧ 1000*Real.cos ((0:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    have close : 1000*|((0:ℝ)*π/30)-((0:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((0:ℝ)*π/30) ((0:ℝ)*π/6) (1000) (1000) 0 anchor0 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((895:Int):ℝ) ≤ 1000*Real.cos ((1:ℝ)*π/30) ∧ 1000*Real.cos ((1:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    have close : 1000*|((1:ℝ)*π/30)-((0:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((1:ℝ)*π/30) ((0:ℝ)*π/6) (1000) (1000) 105 anchor0 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((790:Int):ℝ) ≤ 1000*Real.cos ((2:ℝ)*π/30) ∧ 1000*Real.cos ((2:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    have close : 1000*|((2:ℝ)*π/30)-((0:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((2:ℝ)*π/30) ((0:ℝ)*π/6) (1000) (1000) 210 anchor0 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((656:Int):ℝ) ≤ 1000*Real.cos ((3:ℝ)*π/30) ∧ 1000*Real.cos ((3:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    have close : 1000*|((3:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((3:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 210 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((761:Int):ℝ) ≤ 1000*Real.cos ((4:ℝ)*π/30) ∧ 1000*Real.cos ((4:ℝ)*π/30) ≤ ((972:Int):ℝ)
    have close : 1000*|((4:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((4:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 105 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((866:Int):ℝ) ≤ 1000*Real.cos ((5:ℝ)*π/30) ∧ 1000*Real.cos ((5:ℝ)*π/30) ≤ ((867:Int):ℝ)
    have close : 1000*|((5:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((5:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 0 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((761:Int):ℝ) ≤ 1000*Real.cos ((6:ℝ)*π/30) ∧ 1000*Real.cos ((6:ℝ)*π/30) ≤ ((972:Int):ℝ)
    have close : 1000*|((6:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((6:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 105 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((656:Int):ℝ) ≤ 1000*Real.cos ((7:ℝ)*π/30) ∧ 1000*Real.cos ((7:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    have close : 1000*|((7:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((7:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 210 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((290:Int):ℝ) ≤ 1000*Real.cos ((8:ℝ)*π/30) ∧ 1000*Real.cos ((8:ℝ)*π/30) ≤ ((710:Int):ℝ)
    have close : 1000*|((8:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((8:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 210 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((395:Int):ℝ) ≤ 1000*Real.cos ((9:ℝ)*π/30) ∧ 1000*Real.cos ((9:ℝ)*π/30) ≤ ((605:Int):ℝ)
    have close : 1000*|((9:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((9:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 105 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((500:Int):ℝ) ≤ 1000*Real.cos ((10:ℝ)*π/30) ∧ 1000*Real.cos ((10:ℝ)*π/30) ≤ ((500:Int):ℝ)
    have close : 1000*|((10:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((10:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 0 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((395:Int):ℝ) ≤ 1000*Real.cos ((11:ℝ)*π/30) ∧ 1000*Real.cos ((11:ℝ)*π/30) ≤ ((605:Int):ℝ)
    have close : 1000*|((11:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((11:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 105 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((290:Int):ℝ) ≤ 1000*Real.cos ((12:ℝ)*π/30) ∧ 1000*Real.cos ((12:ℝ)*π/30) ≤ ((710:Int):ℝ)
    have close : 1000*|((12:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((12:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 210 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-210:Int):ℝ) ≤ 1000*Real.cos ((13:ℝ)*π/30) ∧ 1000*Real.cos ((13:ℝ)*π/30) ≤ ((210:Int):ℝ)
    have close : 1000*|((13:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((13:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 210 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-105:Int):ℝ) ≤ 1000*Real.cos ((14:ℝ)*π/30) ∧ 1000*Real.cos ((14:ℝ)*π/30) ≤ ((105:Int):ℝ)
    have close : 1000*|((14:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((14:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 105 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((0:Int):ℝ) ≤ 1000*Real.cos ((15:ℝ)*π/30) ∧ 1000*Real.cos ((15:ℝ)*π/30) ≤ ((0:Int):ℝ)
    have close : 1000*|((15:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((15:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 0 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-105:Int):ℝ) ≤ 1000*Real.cos ((16:ℝ)*π/30) ∧ 1000*Real.cos ((16:ℝ)*π/30) ≤ ((105:Int):ℝ)
    have close : 1000*|((16:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((16:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 105 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-210:Int):ℝ) ≤ 1000*Real.cos ((17:ℝ)*π/30) ∧ 1000*Real.cos ((17:ℝ)*π/30) ≤ ((210:Int):ℝ)
    have close : 1000*|((17:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((17:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 210 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-710:Int):ℝ) ≤ 1000*Real.cos ((18:ℝ)*π/30) ∧ 1000*Real.cos ((18:ℝ)*π/30) ≤ ((-290:Int):ℝ)
    have close : 1000*|((18:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((18:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 210 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-605:Int):ℝ) ≤ 1000*Real.cos ((19:ℝ)*π/30) ∧ 1000*Real.cos ((19:ℝ)*π/30) ≤ ((-395:Int):ℝ)
    have close : 1000*|((19:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((19:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 105 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-500:Int):ℝ) ≤ 1000*Real.cos ((20:ℝ)*π/30) ∧ 1000*Real.cos ((20:ℝ)*π/30) ≤ ((-500:Int):ℝ)
    have close : 1000*|((20:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((20:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 0 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-605:Int):ℝ) ≤ 1000*Real.cos ((21:ℝ)*π/30) ∧ 1000*Real.cos ((21:ℝ)*π/30) ≤ ((-395:Int):ℝ)
    have close : 1000*|((21:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((21:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 105 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-710:Int):ℝ) ≤ 1000*Real.cos ((22:ℝ)*π/30) ∧ 1000*Real.cos ((22:ℝ)*π/30) ≤ ((-290:Int):ℝ)
    have close : 1000*|((22:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((22:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 210 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((23:ℝ)*π/30) ∧ 1000*Real.cos ((23:ℝ)*π/30) ≤ ((-656:Int):ℝ)
    have close : 1000*|((23:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((23:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 210 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-972:Int):ℝ) ≤ 1000*Real.cos ((24:ℝ)*π/30) ∧ 1000*Real.cos ((24:ℝ)*π/30) ≤ ((-761:Int):ℝ)
    have close : 1000*|((24:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((24:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 105 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-867:Int):ℝ) ≤ 1000*Real.cos ((25:ℝ)*π/30) ∧ 1000*Real.cos ((25:ℝ)*π/30) ≤ ((-866:Int):ℝ)
    have close : 1000*|((25:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((25:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 0 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-972:Int):ℝ) ≤ 1000*Real.cos ((26:ℝ)*π/30) ∧ 1000*Real.cos ((26:ℝ)*π/30) ≤ ((-761:Int):ℝ)
    have close : 1000*|((26:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((26:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 105 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((27:ℝ)*π/30) ∧ 1000*Real.cos ((27:ℝ)*π/30) ≤ ((-656:Int):ℝ)
    have close : 1000*|((27:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((27:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 210 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((28:ℝ)*π/30) ∧ 1000*Real.cos ((28:ℝ)*π/30) ≤ ((-790:Int):ℝ)
    have close : 1000*|((28:ℝ)*π/30)-((6:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((28:ℝ)*π/30) ((6:ℝ)*π/6) (-1000) (-1000) 210 anchor6 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((29:ℝ)*π/30) ∧ 1000*Real.cos ((29:ℝ)*π/30) ≤ ((-895:Int):ℝ)
    have close : 1000*|((29:ℝ)*π/30)-((6:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((29:ℝ)*π/30) ((6:ℝ)*π/6) (-1000) (-1000) 105 anchor6 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((30:ℝ)*π/30) ∧ 1000*Real.cos ((30:ℝ)*π/30) ≤ ((-1000:Int):ℝ)
    have close : 1000*|((30:ℝ)*π/30)-((6:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((30:ℝ)*π/30) ((6:ℝ)*π/6) (-1000) (-1000) 0 anchor6 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((31:ℝ)*π/30) ∧ 1000*Real.cos ((31:ℝ)*π/30) ≤ ((-895:Int):ℝ)
    rw [show ((31:ℝ)*π/30)=2*π-((29:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((29:ℝ)*π/30)-((6:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((29:ℝ)*π/30) ((6:ℝ)*π/6) (-1000) (-1000) 105 anchor6 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((32:ℝ)*π/30) ∧ 1000*Real.cos ((32:ℝ)*π/30) ≤ ((-790:Int):ℝ)
    rw [show ((32:ℝ)*π/30)=2*π-((28:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((28:ℝ)*π/30)-((6:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((28:ℝ)*π/30) ((6:ℝ)*π/6) (-1000) (-1000) 210 anchor6 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((33:ℝ)*π/30) ∧ 1000*Real.cos ((33:ℝ)*π/30) ≤ ((-656:Int):ℝ)
    rw [show ((33:ℝ)*π/30)=2*π-((27:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((27:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((27:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 210 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-972:Int):ℝ) ≤ 1000*Real.cos ((34:ℝ)*π/30) ∧ 1000*Real.cos ((34:ℝ)*π/30) ≤ ((-761:Int):ℝ)
    rw [show ((34:ℝ)*π/30)=2*π-((26:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((26:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((26:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 105 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-867:Int):ℝ) ≤ 1000*Real.cos ((35:ℝ)*π/30) ∧ 1000*Real.cos ((35:ℝ)*π/30) ≤ ((-866:Int):ℝ)
    rw [show ((35:ℝ)*π/30)=2*π-((25:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((25:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((25:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 0 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-972:Int):ℝ) ≤ 1000*Real.cos ((36:ℝ)*π/30) ∧ 1000*Real.cos ((36:ℝ)*π/30) ≤ ((-761:Int):ℝ)
    rw [show ((36:ℝ)*π/30)=2*π-((24:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((24:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((24:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 105 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-1000:Int):ℝ) ≤ 1000*Real.cos ((37:ℝ)*π/30) ∧ 1000*Real.cos ((37:ℝ)*π/30) ≤ ((-656:Int):ℝ)
    rw [show ((37:ℝ)*π/30)=2*π-((23:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((23:ℝ)*π/30)-((5:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((23:ℝ)*π/30) ((5:ℝ)*π/6) (-867) (-866) 210 anchor5 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-710:Int):ℝ) ≤ 1000*Real.cos ((38:ℝ)*π/30) ∧ 1000*Real.cos ((38:ℝ)*π/30) ≤ ((-290:Int):ℝ)
    rw [show ((38:ℝ)*π/30)=2*π-((22:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((22:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((22:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 210 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-605:Int):ℝ) ≤ 1000*Real.cos ((39:ℝ)*π/30) ∧ 1000*Real.cos ((39:ℝ)*π/30) ≤ ((-395:Int):ℝ)
    rw [show ((39:ℝ)*π/30)=2*π-((21:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((21:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((21:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 105 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-500:Int):ℝ) ≤ 1000*Real.cos ((40:ℝ)*π/30) ∧ 1000*Real.cos ((40:ℝ)*π/30) ≤ ((-500:Int):ℝ)
    rw [show ((40:ℝ)*π/30)=2*π-((20:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((20:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((20:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 0 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-605:Int):ℝ) ≤ 1000*Real.cos ((41:ℝ)*π/30) ∧ 1000*Real.cos ((41:ℝ)*π/30) ≤ ((-395:Int):ℝ)
    rw [show ((41:ℝ)*π/30)=2*π-((19:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((19:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((19:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 105 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-710:Int):ℝ) ≤ 1000*Real.cos ((42:ℝ)*π/30) ∧ 1000*Real.cos ((42:ℝ)*π/30) ≤ ((-290:Int):ℝ)
    rw [show ((42:ℝ)*π/30)=2*π-((18:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((18:ℝ)*π/30)-((4:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((18:ℝ)*π/30) ((4:ℝ)*π/6) (-500) (-500) 210 anchor4 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-210:Int):ℝ) ≤ 1000*Real.cos ((43:ℝ)*π/30) ∧ 1000*Real.cos ((43:ℝ)*π/30) ≤ ((210:Int):ℝ)
    rw [show ((43:ℝ)*π/30)=2*π-((17:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((17:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((17:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 210 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-105:Int):ℝ) ≤ 1000*Real.cos ((44:ℝ)*π/30) ∧ 1000*Real.cos ((44:ℝ)*π/30) ≤ ((105:Int):ℝ)
    rw [show ((44:ℝ)*π/30)=2*π-((16:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((16:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((16:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 105 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((0:Int):ℝ) ≤ 1000*Real.cos ((45:ℝ)*π/30) ∧ 1000*Real.cos ((45:ℝ)*π/30) ≤ ((0:Int):ℝ)
    rw [show ((45:ℝ)*π/30)=2*π-((15:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((15:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((15:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 0 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-105:Int):ℝ) ≤ 1000*Real.cos ((46:ℝ)*π/30) ∧ 1000*Real.cos ((46:ℝ)*π/30) ≤ ((105:Int):ℝ)
    rw [show ((46:ℝ)*π/30)=2*π-((14:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((14:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((14:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 105 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((-210:Int):ℝ) ≤ 1000*Real.cos ((47:ℝ)*π/30) ∧ 1000*Real.cos ((47:ℝ)*π/30) ≤ ((210:Int):ℝ)
    rw [show ((47:ℝ)*π/30)=2*π-((13:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((13:ℝ)*π/30)-((3:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((13:ℝ)*π/30) ((3:ℝ)*π/6) (0) (0) 210 anchor3 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((290:Int):ℝ) ≤ 1000*Real.cos ((48:ℝ)*π/30) ∧ 1000*Real.cos ((48:ℝ)*π/30) ≤ ((710:Int):ℝ)
    rw [show ((48:ℝ)*π/30)=2*π-((12:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((12:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((12:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 210 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((395:Int):ℝ) ≤ 1000*Real.cos ((49:ℝ)*π/30) ∧ 1000*Real.cos ((49:ℝ)*π/30) ≤ ((605:Int):ℝ)
    rw [show ((49:ℝ)*π/30)=2*π-((11:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((11:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((11:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 105 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((500:Int):ℝ) ≤ 1000*Real.cos ((50:ℝ)*π/30) ∧ 1000*Real.cos ((50:ℝ)*π/30) ≤ ((500:Int):ℝ)
    rw [show ((50:ℝ)*π/30)=2*π-((10:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((10:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((10:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 0 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((395:Int):ℝ) ≤ 1000*Real.cos ((51:ℝ)*π/30) ∧ 1000*Real.cos ((51:ℝ)*π/30) ≤ ((605:Int):ℝ)
    rw [show ((51:ℝ)*π/30)=2*π-((9:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((9:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((9:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 105 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((290:Int):ℝ) ≤ 1000*Real.cos ((52:ℝ)*π/30) ∧ 1000*Real.cos ((52:ℝ)*π/30) ≤ ((710:Int):ℝ)
    rw [show ((52:ℝ)*π/30)=2*π-((8:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((8:ℝ)*π/30)-((2:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((8:ℝ)*π/30) ((2:ℝ)*π/6) (500) (500) 210 anchor2 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((656:Int):ℝ) ≤ 1000*Real.cos ((53:ℝ)*π/30) ∧ 1000*Real.cos ((53:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    rw [show ((53:ℝ)*π/30)=2*π-((7:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((7:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((7:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 210 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((761:Int):ℝ) ≤ 1000*Real.cos ((54:ℝ)*π/30) ∧ 1000*Real.cos ((54:ℝ)*π/30) ≤ ((972:Int):ℝ)
    rw [show ((54:ℝ)*π/30)=2*π-((6:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((6:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((6:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 105 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((866:Int):ℝ) ≤ 1000*Real.cos ((55:ℝ)*π/30) ∧ 1000*Real.cos ((55:ℝ)*π/30) ≤ ((867:Int):ℝ)
    rw [show ((55:ℝ)*π/30)=2*π-((5:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((5:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 0 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((5:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 0 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((761:Int):ℝ) ≤ 1000*Real.cos ((56:ℝ)*π/30) ∧ 1000*Real.cos ((56:ℝ)*π/30) ≤ ((972:Int):ℝ)
    rw [show ((56:ℝ)*π/30)=2*π-((4:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((4:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((4:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 105 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((656:Int):ℝ) ≤ 1000*Real.cos ((57:ℝ)*π/30) ∧ 1000*Real.cos ((57:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    rw [show ((57:ℝ)*π/30)=2*π-((3:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((3:ℝ)*π/30)-((1:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((3:ℝ)*π/30) ((1:ℝ)*π/6) (866) (867) 210 anchor1 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((790:Int):ℝ) ≤ 1000*Real.cos ((58:ℝ)*π/30) ∧ 1000*Real.cos ((58:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    rw [show ((58:ℝ)*π/30)=2*π-((2:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((2:ℝ)*π/30)-((0:ℝ)*π/6)| ≤ 210 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((2:ℝ)*π/30) ((0:ℝ)*π/6) (1000) (1000) 210 anchor0 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h
  · change ((895:Int):ℝ) ≤ 1000*Real.cos ((59:ℝ)*π/30) ∧ 1000*Real.cos ((59:ℝ)*π/30) ≤ ((1000:Int):ℝ)
    rw [show ((59:ℝ)*π/30)=2*π-((1:ℝ)*π/30) by ring, Real.cos_two_pi_sub]
    have close : 1000*|((1:ℝ)*π/30)-((0:ℝ)*π/6)| ≤ 105 := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_lt_d2]
    have h := nearby ((1:ℝ)*π/30) ((0:ℝ)*π/6) (1000) (1000) 105 anchor0 close
    norm_num [max_def,min_def] at h ⊢ <;> exact h

#print axioms physical_cosine_intervals
end Erdos132.AbsoluteStar
