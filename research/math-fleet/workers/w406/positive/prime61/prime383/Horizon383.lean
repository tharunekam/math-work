import MathFleet.W406.Horizon383Lower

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

private def hasDivisor (n : ℕ) : Bool :=
  [3,5,11,17,31,53].any fun d => decide (1 < d ∧ d < n ∧ n % d = 0)

private theorem composite_of_divisor {n : ℕ} (h : hasDivisor n = true) : ¬n.Prime := by
  unfold hasDivisor at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true hd
  intro prime
  rcases (Nat.dvd_prime prime).1 (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega

private abbrev priced (k : ℕ) (U : Finset ℕ) : Prop :=
  let q := candidate k 0 U
  1 ≤ k → 1532 ≤ q → q ≤ 18598 → U.Nonempty →
    hasDivisor q = true ∨ 2/((q:ℚ)-1) ≤ ∑ f∈U,price f

private def badMasks (k : ℕ) : Finset (Finset ℕ) :=
  factors.powerset.filter fun U => decide (priced k U) = false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked0 : PLift ((badMasks 0).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked1 : PLift ((badMasks 1).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked2 : PLift ((badMasks 2).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked3 : PLift ((badMasks 3).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked4 : PLift ((badMasks 4).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked5 : PLift ((badMasks 5).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked6 : PLift ((badMasks 6).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked7 : PLift ((badMasks 7).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked8 : PLift ((badMasks 8).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked9 : PLift ((badMasks 9).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked10 : PLift ((badMasks 10).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked11 : PLift ((badMasks 11).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked12 : PLift ((badMasks 12).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked13 : PLift ((badMasks 13).card = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def checked14 : PLift ((badMasks 14).card = 0) := ⟨by decide +kernel⟩

private theorem affordable (k : Fin 15) (U : Finset ℕ) (mem : U ∈ factors.powerset) :
    priced k.val U := by
  have empty : (badMasks k.val).card = 0 := by
    obtain ⟨k, hk⟩ := k
    change k < 15 at hk
    interval_cases k <;> first
      | exact checked0.down
      | exact checked1.down
      | exact checked2.down
      | exact checked3.down
      | exact checked4.down
      | exact checked5.down
      | exact checked6.down
      | exact checked7.down
      | exact checked8.down
      | exact checked9.down
      | exact checked10.down
      | exact checked11.down
      | exact checked12.down
      | exact checked13.down
      | exact checked14.down
  by_contra no
  have member : U ∈ badMasks k.val := Finset.mem_filter.mpr ⟨mem,by simp [no]⟩
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨U,member⟩)) empty

theorem attainable : Bounds 383 0 scale factors 1532 18598 13 price (2/18597) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel⟩
  · intro k
    fin_cases k <;> norm_num
  · intro j U _
    dsimp only
    intro _ lo hi modEq
    change 384 ≤ candidate 1 j.val U at lo
    change candidate 1 j.val U ≤ 18598 at hi
    rw [Nat.mod_eq_of_lt (by omega : candidate 1 j.val U < 2097152)] at modEq
    omega
  · intro k j U hU
    dsimp only
    intro hk lo hi prime used
    have hj : j.val = 0 := by have hj' := j.isLt; omega
    have nonempty : U.Nonempty := used.resolve_left (by simp [hj])
    have covered := affordable ⟨k.val,k.isLt⟩ U hU hk
      (by simpa only [hj] using lo) (by simpa only [hj] using hi) nonempty
    rcases covered with composite | paid
    · exact False.elim (composite_of_divisor composite (by simpa only [hj] using prime))
    · simpa only [hj,Nat.cast_zero,zero_mul,zero_add] using paid

end MathFleet.W406.Prime383Horizon
