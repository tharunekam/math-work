import CommonSites
import TwelveScore

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue Erdos142Interval90.TruthColumns

def rightOnly (w : Nat) := append 0 w 45
def earlyBan (w : Nat) := unavailable (rightOnly w) 29

theorem right_only_sound {s : Nat → Bool} {w : Nat} (word : mask s 45 45 = w)
    (i : Nat) (hit : (rightOnly w).testBit i = true) : i < 90 ∧ s i = true := by
  rw [rightOnly,append_get,←word] at hit
  by_cases early : i < 45
  · simp only [if_pos early,Nat.zero_testBit,Bool.false_eq_true] at hit
  · simp only [if_neg early] at hit
    have inner : i-45 < 45 := by
      apply Nat.lt_of_not_ge
      intro large
      have lower := Nat.ge_two_pow_of_testBit hit
      have grow := Nat.pow_le_pow_right Nat.zero_lt_two large
      have upper := mask_bounded s 45 45
      omega
    rw [mask_testBit s 45 45 _ inner] at hit
    exact ⟨by omega,by simpa only [show 45+(i-45)=i by omega] using hit⟩

theorem right_score {s : Nat → Bool} (free : Free s 90) {w : Nat} (word : mask s 45 45 = w)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score) : count s 0 45 ≤ score 0 45 (earlyBan w) := by
  have front : Free s 45 := fun a d hp hi => free a d hp (by omega)
  exact valid s front 0 45 (earlyBan w) (by decide)
    (fun j h => unavailable_sound free _ (right_only_sound word) 29 j h)

def passed (w : Nat) : Bool :=
  decide (TwelveScore.weight 0 45 (earlyBan w) + count w.testBit 0 45 ≤ 40)

theorem total_of_passed {s : Nat → Bool} (free : Free s 90) {ws : List Nat}
    (checked : ws.all passed = true) (member : mask s 45 45 ∈ ws) : count s 0 90 ≤ 40 := by
  have low := right_score free (rfl : mask s 45 45 = _) TwelveScore.weight TwelveScore.valid
  have ok := of_decide_eq_true (show decide (TwelveScore.weight 0 45 (earlyBan (mask s 45 45)) +
    count (mask s 45 45).testBit 0 45 ≤ 40) = true from List.all_eq_true.mp checked _ member)
  have high := right_population s
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.CrossingMatrix
