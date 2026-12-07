import MathFleet.W406.RaiseCutoff

/-! The least attainable cutoff and the least horizon at that cutoff
for the level-41 prime-281 state of TheBarLab's finite recurrence.
W43 and W36 developed the search and W114 supplied the original feasible row. -/

open Finset
namespace MathFleet.W406.Prime281Horizon
open MathFleet.W114 MathFleet.W406.ForcedForest

private abbrev factors : Finset ℕ := {13,43,61,127,151,281}
private abbrev scale : ℕ := 1099511627776

def price (f : ℕ) : ℚ :=
  if f = 151 then 1/2415 else 2/5068

private def hasDivisor (n : ℕ) : Bool :=
  [3,5,17].any fun d => decide (1 < d ∧ d < n ∧ n % d = 0)

private theorem composite_of_divisor {n : ℕ} (h : hasDivisor n = true) : ¬n.Prime := by
  unfold hasDivisor at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true hd
  intro prime
  rcases (Nat.dvd_prime prime).1 (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega

private abbrev priced (k : ℕ) (U : Finset ℕ) : Prop :=
  let q := candidate k 0 U
  1 ≤ k → 1952 ≤ q → q ≤ 5069 → U.Nonempty →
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

theorem attainable : Bounds 281 0 scale factors 1952 5069 13 price (2/5068) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel⟩
  · intro k
    fin_cases k <;> norm_num
  · intro j U _
    dsimp only
    intro _ lo hi modEq
    change 282 ≤ candidate 1 j.val U at lo
    change candidate 1 j.val U ≤ 5069 at hi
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
    (row : Bounds 281 0 scale factors z H e cost rate) : 1951 < z := by
  have tail (small : z ≤ 1951) : (8:ℚ)/(3*(2^13-2)) ≤ 8/(3*(2^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide)) (by decide +kernel) (by decide +kernel)
  have charge (small : z ≤ 1951) : (2/(3301-1):ℚ) + (2/(5503-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + 0 ≤ (0:ℚ)*rate + ∑ f ∈ factors, cost f := by
    have bounds := row
    obtain ⟨_,low,_,_,hc,_,_,_,_⟩ := bounds
    have pos : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
    have floor : (0:ℚ) ≤ 2 / ((H:ℚ)-1) := div_nonneg (by norm_num) (sub_nonneg.mpr pos.le)
    have p3301 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨13, by decide⟩)
    have p5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨43, by decide⟩)
    have p1951 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨61, by decide⟩)
    have p4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨151, by decide⟩)
    have f281 := floor.trans (hc 281 (by decide +kernel))
    norm_num [factors,Finset.sum_insert] at p3301 p5503 p1951 p4831 ⊢ <;> linarith only [p3301,p5503,p1951,p4831,f281]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem horizon_minimal {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 281 0 scale factors z H e cost rate) (cutoff : z ≤ 4831) : 5069 ≤ H := by
  by_contra! tooSmall
  have bounds := row
  obtain ⟨_,low,_,_,hc,_,_,_,_⟩ := bounds
  have pos : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  have bound : (H:ℚ) ≤ 5068 := by exact_mod_cast (show H ≤ 5068 by omega)
  have floor : (2:ℚ)/(5068-1) ≤ 2/((H:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr pos) (sub_le_sub_right bound 1)
  have tail (small : z ≤ 4831) : (8:ℚ)/(3*(2^13-2)) ≤ 8/(3*(2^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide)) (by decide +kernel) (by decide +kernel)
  have charge (small : z ≤ 4831) : (2/(4831-1):ℚ) + (2/(5068-1):ℚ) + (2/(5068-1):ℚ) + (2/(5068-1):ℚ) + (2/(5068-1):ℚ) + (2/(5068-1):ℚ) ≤ (0:ℚ)*rate + ∑ f ∈ factors, cost f := by
    have p4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (le_trans small (by decide)) (by decide +kernel) (Or.inr ⟨151, by decide⟩)
    have f13 := floor.trans (hc 13 (by decide +kernel))
    have f43 := floor.trans (hc 43 (by decide +kernel))
    have f61 := floor.trans (hc 61 (by decide +kernel))
    have f127 := floor.trans (hc 127 (by decide +kernel))
    have f281 := floor.trans (hc 281 (by decide +kernel))
    norm_num [factors,Finset.sum_insert] at p4831 ⊢ <;> linarith only [p4831,f13,f43,f61,f127,f281]
  exact (not_lt_of_ge cutoff) (cutoffFromBudget row tail charge (by decide +kernel))

theorem least_cutoff : IsLeast
    {z : ℕ | ∃ H e cost rate, Bounds 281 0 scale factors z H e cost rate} 1952 := by
  refine ⟨⟨5069,13,price,2/5068,attainable⟩, ?_⟩
  rintro y ⟨horizon,exponent,cost,rate,row⟩
  have lower := cutoff_minimal row
  omega

theorem least_horizon_window {z : ℕ} (start : 1952 ≤ z) (last : z ≤ 4831) :
    IsLeast {H : ℕ | ∃ e cost rate, Bounds 281 0 scale factors z H e cost rate} 5069 := by
  have here := raiseCutoff attainable start (Or.inl (by omega : z ≤ 5069+1))
  refine ⟨⟨13,price,2/5068,here⟩, ?_⟩
  rintro y ⟨exponent,cost,rate,row⟩
  exact horizon_minimal row last

theorem least_horizon : IsLeast
    {H : ℕ | ∃ e cost rate, Bounds 281 0 scale factors 1952 H e cost rate} 5069 :=
  least_horizon_window (le_refl _) (by decide)

end MathFleet.W406.Prime281Horizon
