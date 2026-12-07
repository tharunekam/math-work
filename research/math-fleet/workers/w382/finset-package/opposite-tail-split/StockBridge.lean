import IntervalCaps
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1

namespace W382Interval.StockBridge

open OMA.Erdos142Physical

/-- The adapter counts from the last cell; the registered library counts from the first. -/
theorem countEq (s : Nat → Bool) (i n : Nat) :
    W382Interval.countOn s i n = FourTermInterval.count s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [W382Interval.headCount, FourTermInterval.count, W382Interval.mark, ih]

theorem freeEq (s : Nat → Bool) (n : Nat) :
    W382Interval.Free s n ↔ FourTermInterval.Free s n := by
  constructor
  · intro free a d hd hend a₀ a₁ a₂ a₃
    exact free a d hd hend ⟨a₀,a₁,a₂,a₃⟩
  · intro free a d hd hend hits
    exact free a d hd hend hits.1 hits.2.1 hits.2.2.1 hits.2.2.2

/-- Bind a full Boolean-word cap to the original one-based Finset statement. -/
theorem originalOfTotal
    (upper : ∀ s, W382Interval.Free s 90 → W382Interval.countOn s 0 90 ≤ 40) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1 := by
  intro T inside free
  let s := FourAP90.selected T
  have input := upper s ((freeEq s 90).mpr (FourAP90.selected_free free 90))
  have split : FourTermInterval.count s 0 90 =
      FourTermInterval.count s 0 45 + FourTermInterval.count s 45 45 :=
    FourTermInterval.count_append s 0 45 45
  obtain ⟨left,right⟩ := FourAP90.half_counts inside
  change FourTermInterval.count s 0 45 = _ at left
  change FourTermInterval.count s 45 45 = _ at right
  rw [countEq,split,left,right] at input
  simpa only [T.card_filter_add_card_filter_not (fun i => i ≤ 45)] using input

end W382Interval.StockBridge
