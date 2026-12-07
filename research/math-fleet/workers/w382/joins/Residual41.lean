import ThinDenseHalf
import ResidualArithmetic

namespace Erdos142Interval90.Remaining
open FourTermInterval FourTermInterval.Capped DenseHalves

def Exact22 : Prop := ∀ t : Nat → Bool, Free t 90 → count t 0 45 = 22 → count t 0 90 ≤ 40

/-- Any half containing at least 22 points leaves at most 18 in the other half. -/
theorem opposite (exact22 : Exact22) {s : Nat → Bool} (h : Free s 90) (dense : 22 ≤ count s 0 45) :
    count s 45 45 ≤ 18 := by
  obtain ⟨t,free,size,same⟩ := thin_left h dense
  have cap := exact22 t free size
  have add : count t 0 90 = count t 0 45 + count t 45 45 := count_append t 0 45 45
  omega

theorem populations (exact22 : Exact22) {s : Nat → Bool} (h : Free s 90) (many : 41 ≤ count s 0 90) :
    RemainingPairs (count s 0 45) (count s 45 45) ∨
    RemainingPairs (count s 45 45) (count s 0 45) := by
  have leftCap : count s 0 45 ≤ 24 := bound_sound ForwardCap45.all h 0 45 (by decide)
  have rightCap : count s 45 45 ≤ 24 := bound_sound ForwardCap45.all h 45 45 (by decide)
  let r := Orientation.reflect 90 s
  have rf : Free r 90 := Orientation.free_reflect h
  have swapL : count r 0 45 = count s 45 45 := Orientation.count_reflect s 90 0 45 (by decide)
  have swapR : count r 45 45 = count s 0 45 := Orientation.count_reflect s 90 45 45 (by decide)
  have left := @opposite exact22 s h
  have right := @opposite exact22 r rf
  rw [swapL,swapR] at right
  have add : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  rcases Nat.le_total (count s 45 45) (count s 0 45) with lr | rl
  · exact Or.inl (ordered lr leftCap (by omega) left)
  · exact Or.inr (ordered rl rightCap (by omega) right)

/-- Only three sharp thresholds are needed once the full 22-point theorem is available. -/
theorem finish (exact22 : Exact22)
    (at21 : ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 21 → count s 45 45 ≤ 19)
    (at23 : ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 23 → count s 45 45 ≤ 17)
    (at24 : ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 24 → count s 45 45 ≤ 16)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  have eliminates (t : Nat → Bool) (ft : Free t 90) :
      ¬ RemainingPairs (count t 0 45) (count t 45 45) := by
    intro sizes
    rcases sizes with h | h | h | h | h
    · have := at21 t ft h.1
      omega
    · have := at21 t ft h.1
      omega
    · have := at23 t ft h.1
      omega
    · have := at24 t ft h.1
      omega
    · have := at24 t ft h.1
      omega
  by_cases bounded : count s 0 90 ≤ 40
  · exact bounded
  · rcases populations exact22 free (by omega) with left | right
    · exact False.elim (eliminates s free left)
    · have L := Orientation.count_reflect s 90 0 45 (by decide)
      have R := Orientation.count_reflect s 90 45 45 (by decide)
      apply False.elim
      apply eliminates (Orientation.reflect 90 s) (Orientation.free_reflect free)
      simpa only [L,R] using right
end Erdos142Interval90.Remaining
