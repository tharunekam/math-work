import Mathlib

namespace Fleet687.Rosser

theorem mixed_lower {a b l u low high : ℝ} (apos : 0≤a) (la : l≤a) (au : a≤u)
    (lb : low≤b) (bh : b≤high) (hpos : 0≤high) :
    l*high-u*(high-low) ≤ a*b := by
  have nu : 0≤u := apos.trans au
  have cut : u*(high-b) ≤ u*(high-low) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left lb high) nu
  calc
    l*high-u*(high-low) ≤ a*high-u*(high-b) :=
      sub_le_sub (mul_le_mul_of_nonneg_right la hpos) cut
    _ ≤ a*b := by nlinarith only [mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bh)]

def scale : ℝ := 79228162514264337593543950336
def lowerLoss : ℝ := 70951960017621237661976225377 / scale
def upperLoss : ℝ := 58937161321635811336625438456 / scale

theorem certified_margin : (1:ℝ)/32 ≤ (1-lowerLoss)-(1+upperLoss)/32 := by
  norm_num [lowerLoss,upperLoss,scale]

theorem mixed_density {q l u low high : ℝ} (qpos : 0≤q) (highpos : 0≤high)
    (gap_nonneg : 0≤high-low) (gap_small : high-low≤high/32)
    (lower : q*(1-lowerLoss)≤l) (upper : u≤q*(1+upperLoss)) :
    q*high/32 ≤ l*high-u*(high-low) := by
  have ushape : 0≤1+upperLoss := by norm_num [upperLoss,scale]
  have loss_bound : u*(high-low) ≤ (q*(1+upperLoss))*(high/32) :=
    (mul_le_mul_of_nonneg_right upper gap_nonneg).trans
      (mul_le_mul_of_nonneg_left gap_small (mul_nonneg qpos ushape))
  calc
    q*high/32 ≤ q*high*((1-lowerLoss)-(1+upperLoss)/32) := by
      have m := mul_le_mul_of_nonneg_left certified_margin (mul_nonneg qpos highpos)
      linarith
    _ = (q*(1-lowerLoss))*high - (q*(1+upperLoss))*(high/32) := by ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_right lower highpos) loss_bound

end Fleet687.Rosser

#print axioms Fleet687.Rosser.mixed_lower
#print axioms Fleet687.Rosser.certified_margin
#print axioms Fleet687.Rosser.mixed_density
