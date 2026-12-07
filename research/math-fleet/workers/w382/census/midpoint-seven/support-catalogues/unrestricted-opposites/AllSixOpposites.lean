import OppositeHalf00
import OppositeHalf01
import OppositeHalf02
import OppositeHalf03
import OppositeHalf04
import OppositeHalf05
import OppositeHalf06
import OppositeHalf07
import OppositeHalf08
import OppositeHalf09
import OppositeHalf10
import OppositeHalf11
import OppositeHalf12
import OppositeHalf13
import OppositeHalf14
import OppositeHalf15
import OppositeHalf16
import OppositeHalf17
import OppositeHalf18
import OppositeHalf19
import OppositeHalf20
import OppositeHalf21
import OppositeHalf22
import OppositeHalf23
import OppositeHalf24

namespace Erdos142Interval90.SixSiteOpposites
def allWords : List Nat := words00 ++ words01 ++ words02 ++ words03 ++ words04 ++ words05 ++ words06 ++ words07 ++ words08 ++ words09 ++ words10 ++ words11 ++ words12 ++ words13 ++ words14 ++ words15 ++ words16 ++ words17 ++ words18 ++ words19 ++ words20 ++ words21 ++ words22 ++ words23 ++ words24

private theorem append_sound {xs ys : List Nat} (l : ∀ w ∈ xs, ExcludesTwenty w)
    (r : ∀ w ∈ ys, ExcludesTwenty w) : ∀ w ∈ xs ++ ys, ExcludesTwenty w := by
  intro w member
  rcases List.mem_append.mp member with h | h
  · exact l w h
  · exact r w h

theorem all_excluded : ∀ w ∈ allWords, ExcludesTwenty w :=
  (append_sound excluded00 (append_sound excluded01 (append_sound excluded02 (append_sound excluded03 (append_sound excluded04 (append_sound excluded05 (append_sound excluded06 (append_sound excluded07 (append_sound excluded08 (append_sound excluded09 (append_sound excluded10 (append_sound excluded11 (append_sound excluded12 (append_sound excluded13 (append_sound excluded14 (append_sound excluded15 (append_sound excluded16 (append_sound excluded17 (append_sound excluded18 (append_sound excluded19 (append_sound excluded20 (append_sound excluded21 (append_sound excluded22 (append_sound excluded23 excluded24))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem domain_size : allWords.length = 958 ∧ allWords.Nodup := by decide +kernel

#print axioms all_excluded
#print axioms domain_size
end Erdos142Interval90.SixSiteOpposites
