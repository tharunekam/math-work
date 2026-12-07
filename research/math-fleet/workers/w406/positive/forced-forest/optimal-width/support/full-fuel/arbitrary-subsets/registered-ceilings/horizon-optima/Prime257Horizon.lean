import MathFleet.W406.RaiseCutoff

/-! The least attainable cutoff and the least horizon at that cutoff
for the level-41 prime-257 state of TheBarLab's finite recurrence.
W43 and W36 developed the search and W114 supplied the original feasible row. -/

open Finset
namespace MathFleet.W406.Prime257Horizon
open MathFleet.W114 MathFleet.W406.ForcedForest

private abbrev factors : Finset ℕ := {13,47,61,127,151,257}
private abbrev scale : ℕ := 1099511627776

def price (f : ℕ) : ℚ :=
  if f = 13 then 496/1499025 else if f = 151 then 1/2415 else if f = 257 then 1/2055 else 2/7268

private def hasDivisor (n : ℕ) : Bool :=
  [3,7,17,31].any fun d => decide (1 < d ∧ d < n ∧ n % d = 0)

private theorem composite_of_divisor {n : ℕ} (h : hasDivisor n = true) : ¬n.Prime := by
  unfold hasDivisor at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true hd
  intro prime
  rcases (Nat.dvd_prime prime).1 (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega

private abbrev priced (k : ℕ) (U : Finset ℕ) : Prop :=
  let q := candidate k 0 U
  1 ≤ k → 1952 ≤ q → q ≤ 7269 → U.Nonempty →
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

private theorem affordable (k : Fin 13) (U : Finset ℕ) (mem : U ∈ factors.powerset) :
    priced k.val U := by
  have empty : (badMasks k.val).card = 0 := by
    obtain ⟨k, hk⟩ := k
    change k < 13 at hk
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
  by_contra no
  have member : U ∈ badMasks k.val := Finset.mem_filter.mpr ⟨mem,by simp [no]⟩
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨U,member⟩)) empty

theorem attainable : Bounds 257 0 scale factors 1952 7269 13 price (2/7268) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel⟩
  · intro k
    fin_cases k <;> norm_num
  · intro j U _
    dsimp only
    intro _ lo hi modEq
    change 258 ≤ candidate 1 j.val U at lo
    change candidate 1 j.val U ≤ 7269 at hi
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
    (row : Bounds 257 0 scale factors z H e cost rate) : 1951 < z := by
  have tail (small : z ≤ 1951) : (8:ℚ)/(3*(2^13-2)) ≤ 8/(3*(2^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide)) (by decide +kernel) (by decide +kernel)
  have charge (small : z ≤ 1951) : (2/(3301-1):ℚ) + (2/(770047-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(4111-1):ℚ) ≤ (0:ℚ)*rate + ∑ f ∈ factors, cost f := by
    have p3301 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨13, by decide⟩)
    have p770047 := ForcedPrice.horizonFree (k:=14) (j:=0) (q:=770047) (U:={47})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨47, by decide⟩)
    have p1951 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨61, by decide⟩)
    have p4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨151, by decide⟩)
    have p4111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=4111) (U:={257})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨257, by decide⟩)
    norm_num [factors,Finset.sum_insert] at p3301 p770047 p1951 p4831 p4111 ⊢ <;> linarith only [p3301,p770047,p1951,p4831,p4111]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem horizon_minimal {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 257 0 scale factors z H e cost rate) (cutoff : z ≤ 3301) : 7269 ≤ H := by
  by_contra! tooSmall
  have bounds := row
  obtain ⟨_,low,_,_,hc,_,_,_,_⟩ := bounds
  have pos : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  have bound : (H:ℚ) ≤ 7268 := by exact_mod_cast (show H ≤ 7268 by omega)
  have floor : (2:ℚ)/(7268-1) ≤ 2/((H:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr pos) (sub_le_sub_right bound 1)
  have tail (small : z ≤ 3301) : (8:ℚ)/(3*(2^13-2)) ≤ 8/(3*(2^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide)) (by decide +kernel) (by decide +kernel)
  have charge (small : z ≤ 3301) : (2/(3301-1):ℚ) + (2/(4111-1):ℚ) + (2/(4831-1):ℚ) + (2/(7268-1):ℚ) + (2/(7268-1):ℚ) ≤ (0:ℚ)*rate + ∑ f ∈ factors, cost f := by
    have p3301 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨13, by decide⟩)
    have p4111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=4111) (U:={257})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨257, by decide⟩)
    have p4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨151, by decide⟩)
    have f47 := floor.trans (hc 47 (by decide +kernel))
    have f61 := floor.trans (hc 61 (by decide +kernel))
    norm_num [factors,Finset.sum_insert] at p3301 p4111 p4831 ⊢ <;> linarith only [p3301,p4111,p4831,f47,f61]
  exact (not_lt_of_ge cutoff) (cutoffFromBudget row tail charge (by decide +kernel))

theorem least_cutoff : IsLeast
    {z : ℕ | ∃ H e cost rate, Bounds 257 0 scale factors z H e cost rate} 1952 := by
  refine ⟨⟨7269,13,price,2/7268,attainable⟩, ?_⟩
  rintro y ⟨horizon,exponent,cost,rate,row⟩
  have lower := cutoff_minimal row
  omega

theorem least_horizon_window {z : ℕ} (start : 1952 ≤ z) (last : z ≤ 3301) :
    IsLeast {H : ℕ | ∃ e cost rate, Bounds 257 0 scale factors z H e cost rate} 7269 := by
  have here := raiseCutoff attainable start (Or.inl (by omega : z ≤ 7269+1))
  refine ⟨⟨13,price,2/7268,here⟩, ?_⟩
  rintro y ⟨exponent,cost,rate,row⟩
  exact horizon_minimal row last

theorem least_horizon : IsLeast
    {H : ℕ | ∃ e cost rate, Bounds 257 0 scale factors 1952 H e cost rate} 7269 :=
  least_horizon_window (le_refl _) (by decide)

end MathFleet.W406.Prime257Horizon
