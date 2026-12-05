import AdjacentSampleGroup000
import AdjacentBank
namespace Erdos142Interval90.AdjacentHalves
open FourTermInterval FourTermInterval.Extrema
theorem bound12453855102775 {s : Nat → Bool} (free : Free s 90)
    (h : mask s 0 45 = 12453855102775) : count s 0 90 ≤ 40 :=
  AdjacentSampleGroup000.family bounds_sound free (by simp [AdjacentSampleGroup000.words,h])
#print axioms bound12453855102775
end Erdos142Interval90.AdjacentHalves
