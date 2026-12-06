import MathFleet.W406.HorizonFreePrice

/-! For the original prime-383 boundary, 18598 is the smallest attainable
horizon at cutoff 1532. The lower bound also holds through cutoff 1663,
the last cutoff before a fifth child appears. -/
open Finset

namespace MathFleet.W406.Prime383Horizon
open MathFleet.W114

private abbrev factors : Finset ℕ := {13,43,47,61,127,151,383}
private abbrev scale : ℕ := 70368744177664

def price (f : ℕ) : ℚ :=
  if f = 13 then 1/831 else if f = 43 then 1/2751
  else if f = 61 then 1/975 else if f = 151 then 1/2415 else 2/18597

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem attainable : Bounds 383 0 scale factors 1532 18598 13 price (2/18597) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem lower_bound {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (cutoff : z ≤ 1663) (row : Bounds 383 0 scale factors z H e cost rate) :
    18598 ≤ H := by
  by_contra! smaller
  have bounds := row
  obtain ⟨he,hH,_,_,floorCost,mersenne,_,_,budget⟩ := bounds
  have heMax : e ≤ 13 := by
    by_contra! larger
    have hm := mersenne ⟨13,larger⟩
    change 8191 < z ∨ ¬Nat.Prime 8191 ∨ 8191 ∈ ({23,137,547} : Finset ℕ) at hm
    rcases hm with small | composite | excluded
    · omega
    · exact composite (by decide +kernel)
    · exact (by decide : 8191 ∉ ({23,137,547} : Finset ℕ)) excluded
  have powerMin : (4:ℚ) ≤ 2^e := calc
    (4:ℚ) = 2^2 := by norm_num
    _ ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
  have powerMax : (2:ℚ)^e ≤ 8192 := calc
    (2:ℚ)^e ≤ 2^13 := pow_le_pow_right₀ (by norm_num) heMax
    _ = 8192 := by norm_num
  have ePos : 0 < 3*((2:ℚ)^e-2) := by linarith only [powerMin]
  have exponentCharge : (8:ℚ)/24570 ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply (le_div_iff₀ ePos).2
    linarith only [powerMax]
  have hMin : (2:ℚ) ≤ H := by exact_mod_cast hH
  have hMax : (H:ℚ) ≤ 18597 := by exact_mod_cast (show H ≤ 18597 by omega)
  have floorBound : (2:ℚ)/18596 ≤ 2/((H:ℚ)-1) := by
    apply (le_div_iff₀ (show 0 < (H:ℚ)-1 by linarith only [hMin])).2
    linarith only [hMax]
  have c47 := floorBound.trans (floorCost 47 (by decide))
  have c127 := floorBound.trans (floorCost 127 (by decide))
  have c383 := floorBound.trans (floorCost 383 (by decide))
  have c13 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=1663) (U:={13})
    row (by decide) (by decide) (by decide) (by decide) cutoff (by decide) (Or.inr ⟨13,by decide⟩)
  have c43 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inr ⟨43,by decide⟩)
  have c61 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inr ⟨61,by decide⟩)
  have c151 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inr ⟨151,by decide⟩)
  have cap : max 2097153 (min H (6*z-1)) = 2097153 :=
    max_eq_left ((min_le_right _ _).trans (by omega))
  have prod : 3^(0+1) * (∏ f∈factors,f) = 35313453991569 := by decide +kernel
  rw [cap,prod] at budget
  norm_num [factors, scale, Finset.sum_insert] at budget
  norm_num only [Nat.cast_zero,zero_mul,zero_add,Finset.sum_singleton,Nat.cast_ofNat] at c13 c43 c61 c151
  linarith only [budget, exponentCharge, c13, c43, c47, c61, c127, c151, c383]

end MathFleet.W406.Prime383Horizon
