import Orientation
import ForwardCap45

namespace Erdos142Interval90.DenseFinish
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped

def AtPopulation (n : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = n → count s 0 90 ≤ 40

/-- Every board exceeding forty points has a half with at least twenty-one.
The four possible sizes of that half are measured on its original 45 sites. -/
theorem upper_of_dense (p21 : AtPopulation 21) (p22 : AtPopulation 22)
    (p23 : AtPopulation 23) (p24 : AtPopulation 24)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  have oriented (u : Nat → Bool) (legal : Free u 90) (dense : 21 ≤ count u 0 45) :
      count u 0 90 ≤ 40 := by
    have cap : count u 0 45 ≤ 24 := bound_sound ForwardCap45.all legal 0 45 (by decide)
    have options : count u 0 45 = 21 ∨ count u 0 45 = 22 ∨
        count u 0 45 = 23 ∨ count u 0 45 = 24 := by omega
    rcases options with h | h | h | h
    · exact p21 u legal h
    · exact p22 u legal h
    · exact p23 u legal h
    · exact p24 u legal h
  by_cases left : 21 ≤ count s 0 45
  · exact oriented s free left
  by_cases right : 21 ≤ count s 45 45
  · have half : count (Orientation.reflect 90 s) 0 45 = count s 45 45 :=
      Orientation.count_reflect s 90 0 45 (by decide)
    have whole : count (Orientation.reflect 90 s) 0 90 = count s 0 90 :=
      Orientation.count_reflect s 90 0 90 (by decide)
    rw [←whole]
    exact oriented _ (Orientation.free_reflect free) (by omega)
  · have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
    omega

end Erdos142Interval90.DenseFinish
