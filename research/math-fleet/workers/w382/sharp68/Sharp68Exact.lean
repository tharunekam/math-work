import Sharp68Large
import CommonSuffix12Complete
import CommonSuffix13Complete
import CommonSuffix14Complete

namespace Erdos142Interval90.Sharp68
open FourTermInterval

theorem upper {s : Nat → Bool} (free : Free s 68) : count s 0 68 ≤ 33 :=
  combine largeEnd CrossingMatrix.Suffix12.original CrossingMatrix.Suffix13.original CrossingMatrix.Suffix14.original free

theorem exact_maximum : (∀ s : Nat → Bool, Free s 68 → count s 0 68 ≤ 33) ∧
    (∃ s : Nat → Bool, Free s 68 ∧ count s 0 68 = 33) := ⟨fun _ free => upper free, attained⟩

end Erdos142Interval90.Sharp68
