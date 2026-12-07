import MathFleet.W406.RaiseCutoff

/-! The least attainable cutoff and the least horizon at that cutoff
for the level-41 prime-191 state of TheBarLab's finite recurrence.
W43 and W36 developed the search and W114 supplied the original feasible row. -/

open Finset
namespace MathFleet.W406.Prime191Horizon
open MathFleet.W114 MathFleet.W406.ForcedForest

private abbrev factors : Finset ℕ := {13,43,47,61,127,151,191}
private abbrev scale : ℕ := 35184372088832

def price (f : ℕ) : ℚ :=
  if f = 13 then 2369455/10670408658 else if f = 61 then 6593/70664958 else 2/24652

private def hasDivisor (n : ℕ) : Bool :=
  [3,5,7,17,37,53,59,67].any fun d => decide (1 < d ∧ d < n ∧ n % d = 0)

private theorem composite_of_divisor {n : ℕ} (h : hasDivisor n = true) : ¬n.Prime := by
  unfold hasDivisor at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true hd
  intro prime
  rcases (Nat.dvd_prime prime).1 (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega

private abbrev priced (k : ℕ) (U : Finset ℕ) : Prop :=
  let q := candidate k 0 U
  1 ≤ k → 5504 ≤ q → q ≤ 24653 → U.Nonempty →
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

theorem attainable : Bounds 191 0 scale factors 5504 24653 13 price (2/24652) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel⟩
  · intro k
    fin_cases k <;> norm_num
  · intro j U _
    dsimp only
    intro _ lo hi modEq
    change 192 ≤ candidate 1 j.val U at lo
    change candidate 1 j.val U ≤ 24653 at hi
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


theorem cutoff_minimal {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 191 0 scale factors z H e cost rate) : 5503 < z := by
  have tail (small : z ≤ 5503) : (8:ℚ)/(3*(2^13-2)) ≤ 8/(3*(2^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide)) (by decide +kernel) (by decide +kernel)
  have charge (small : z ≤ 5503) : (2/(6343-1):ℚ) + (2/(28387-1):ℚ) + (2/(388111-1):ℚ) + (2/(5503-1):ℚ) ≤ (0:ℚ)*rate + ∑ f ∈ factors, cost f := by
    have p6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨13, by decide⟩)
    have p28387 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=28387) (U:={47,151})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨47, by decide⟩)
    have p388111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=388111) (U:={127,191})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨127, by decide⟩)
    have p5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨43, by decide⟩)
    norm_num [factors,Finset.sum_insert] at p6343 p28387 p388111 p5503 ⊢ <;> linarith only [p6343,p28387,p388111,p5503]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem horizon_minimal {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 191 0 scale factors z H e cost rate) (cutoff : z ≤ 6343) : 24653 ≤ H := by
  by_contra! tooSmall
  have bounds := row
  obtain ⟨_,low,_,_,hc,_,_,_,_⟩ := bounds
  have pos : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  have bound : (H:ℚ) ≤ 24652 := by exact_mod_cast (show H ≤ 24652 by omega)
  have floor : (2:ℚ)/(24652-1) ≤ 2/((H:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr pos) (sub_le_sub_right bound 1)
  have tail (small : z ≤ 6343) : (8:ℚ)/(3*(2^13-2)) ≤ 8/(3*(2^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide)) (by decide +kernel) (by decide +kernel)
  have charge (small : z ≤ 6343) : (2/(6343-1):ℚ) + (2/(24652-1):ℚ) + (2/(24652-1):ℚ) + (2/(24652-1):ℚ) + (2/(24652-1):ℚ) + (2/(24652-1):ℚ) ≤ (0:ℚ)*rate + ∑ f ∈ factors, cost f := by
    have p6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨13, by decide⟩)
    have f43 := floor.trans (hc 43 (by decide +kernel))
    have f47 := floor.trans (hc 47 (by decide +kernel))
    have f127 := floor.trans (hc 127 (by decide +kernel))
    have f151 := floor.trans (hc 151 (by decide +kernel))
    have f191 := floor.trans (hc 191 (by decide +kernel))
    norm_num [factors,Finset.sum_insert] at p6343 ⊢ <;> linarith only [p6343,f43,f47,f127,f151,f191]
  exact (not_lt_of_ge cutoff) (cutoffFromBudget row tail charge (by decide +kernel))

theorem least_cutoff : IsLeast
    {z : ℕ | ∃ H e cost rate, Bounds 191 0 scale factors z H e cost rate} 5504 := by
  refine ⟨⟨24653,13,price,2/24652,attainable⟩, ?_⟩
  rintro y ⟨horizon,exponent,cost,rate,row⟩
  have lower := cutoff_minimal row
  omega

theorem least_horizon_window {z : ℕ} (start : 5504 ≤ z) (last : z ≤ 6343) :
    IsLeast {H : ℕ | ∃ e cost rate, Bounds 191 0 scale factors z H e cost rate} 24653 := by
  have here := raiseCutoff attainable start (Or.inl (by omega : z ≤ 24653+1))
  refine ⟨⟨13,price,2/24652,here⟩, ?_⟩
  rintro y ⟨exponent,cost,rate,row⟩
  exact horizon_minimal row last

theorem least_horizon : IsLeast
    {H : ℕ | ∃ e cost rate, Bounds 191 0 scale factors 5504 H e cost rate} 24653 :=
  least_horizon_window (le_refl _) (by decide)

end MathFleet.W406.Prime191Horizon
