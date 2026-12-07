import MathFleet.W114.OneStep

/-! Reduce the horizon in a legal prime-price row while preserving its precise
successor parameters. The cutoff and exponent are unchanged. -/
open Finset
namespace MathFleet.W406.HorizonCompression
open MathFleet.W114

def raiseFloor (h : ℕ) (price : ℚ) : ℚ := max (2/((h:ℚ)-1)) price

theorem lowerWithPrices {b c D z H e h : ℕ} {X : Finset ℕ}
    {cost newCost : ℕ → ℚ} {rate newRate : ℚ} (row : Bounds b c D X z H e cost rate)
    (two : 2 ≤ h) (shorter : h ≤ H) (rateFloor : 2/((h:ℚ)-1) ≤ newRate)
    (costFloor : ∀ f ∈ X, 2/((h:ℚ)-1) ≤ newCost f) (rateUp : rate ≤ newRate)
    (costUp : ∀ f ∈ X, cost f ≤ newCost f)
    (budget : (1:ℚ)/(max 2097153 (min h (6*z-1)):ℕ) + 8/(3*((2:ℚ)^e-2)) +
       ((c:ℚ)*newRate + ∑ f ∈ X,newCost f) <
       1-((D:ℚ)/(3^(c+1)*(∏ f ∈ X,f):ℕ))/2-1/(2:ℚ)^100) :
    Bounds b c D X z h e newCost newRate := by
  obtain ⟨he,_,scale,_,_,mersenne,special,price,_⟩ := row
  refine ⟨he,two,scale,rateFloor,costFloor,mersenne,?_,?_,budget⟩
  · intro j U member
    dsimp only
    intro used low high congruence
    exact special j U member used low (high.trans (max_le_max_left _ shorter)) congruence
  · intro k j U member
    dsimp only
    intro digit low high prime used
    have power : 2^k.val ≤ h+1 :=
      (Nat.le_log2 (Nat.succ_ne_zero h)).1 (Nat.le_of_lt_succ k.isLt)
    let old : Fin ((H+1).log2+1) := ⟨k.val,Nat.lt_succ_of_le
      ((Nat.le_log2 (Nat.succ_ne_zero H)).2 (power.trans (Nat.succ_le_succ shorter)))⟩
    have original := price old j U member digit low (high.trans shorter) prime used
    have increased : (j.val:ℚ)*rate + ∑ f ∈ U,cost f ≤
        (j.val:ℚ)*newRate + ∑ f ∈ U,newCost f :=
      add_le_add (mul_le_mul_of_nonneg_left rateUp (Nat.cast_nonneg _))
        (Finset.sum_le_sum fun f hf => costUp f (Finset.mem_powerset.mp member hf))
    exact original.trans increased

theorem lowerHorizon {b c D z H e h : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate)
    (two : 2 ≤ h) (shorter : h ≤ H)
    (budget : (1:ℚ)/(max 2097153 (min h (6*z-1)):ℕ) + 8/(3*((2:ℚ)^e-2)) +
       ((c:ℚ)*raiseFloor h rate + ∑ f ∈ X,raiseFloor h (cost f)) <
       1-((D:ℚ)/(3^(c+1)*(∏ f ∈ X,f):ℕ))/2-1/(2:ℚ)^100) :
    Bounds b c D X z h e (fun f => raiseFloor h (cost f)) (raiseFloor h rate) := by
  exact lowerWithPrices row two shorter (le_max_left _ _) (fun _ _ => le_max_left _ _)
    (le_max_right _ _) (fun _ _ => le_max_right _ _) budget

end MathFleet.W406.HorizonCompression
