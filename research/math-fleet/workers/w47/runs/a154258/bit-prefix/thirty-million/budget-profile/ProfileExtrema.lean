module
public import ShortOriginal
import MiddleLower
import ProfileWitnessesCore

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

theorem middle_least_original {p s t : Nat} (prime : p.Prime) (hs : 1 < s) (ht : 1 < t)
    (eq : p + Nat.fib s + Nat.fib t ^ 2 = 10364108) :
    188497 ≤ Nat.fib s + Nat.fib t ^ 2 := by
  have ce : p + (Core.fibPair s).1 + (Core.fibPair t).1 ^ 2 = 10364108 := by
    simpa only [Core.fibPair_eq] using eq
  simpa only [Core.fibPair_eq] using Middle.least_shift_at_10364108 p s t
    ((Core.prime_iff_unit_factors p).mp prime).2 hs ht ce

theorem short_attainment : OriginalBounded 121397 3527890 :=
  original_of_core short_attainment_core

theorem middle_attainment : OriginalBounded 188497 10364108 :=
  original_of_core middle_attainment_core

#print axioms middle_least_original
#print axioms short_attainment
#print axioms middle_attainment
end A154258.SegmentedPrimeCover
