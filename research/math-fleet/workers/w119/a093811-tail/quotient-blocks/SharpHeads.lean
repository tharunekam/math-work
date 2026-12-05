prelude
import HInterval99x0
import HInterval99x500
import HInterval99x625
import HInterval99x750
import HInterval99x782
import HInterval99x813
import HInterval99x875
import HInterval99x891
import HInterval99x907
import HInterval99x938
import HInterval99x969
import HInterval99x985
import HInterval99x993
import HInterval99x999
import HInterval999x0
import HInterval999x500
import HInterval999x750
import HInterval999x813
import HInterval999x875
import HInterval999x907
import HInterval999x938
import HInterval999x969
import HInterval999x985
import HInterval999x993
import HInterval999x999

namespace A093811.ThreeDigitEnvelope

theorem bound99 {y : Nat} (hy : y<1000) : sumAt y 99≤2076 := by
  by_cases h0 : y≤499
  · have e := intervalSum_sound (lo:=0) (hi:=499) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x0] at e
    omega
  by_cases h500 : y≤624
  · have e := intervalSum_sound (lo:=500) (hi:=624) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x500] at e
    omega
  by_cases h625 : y≤749
  · have e := intervalSum_sound (lo:=625) (hi:=749) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x625] at e
    omega
  by_cases h750 : y≤781
  · have e := intervalSum_sound (lo:=750) (hi:=781) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x750] at e
    omega
  by_cases h782 : y≤812
  · have e := intervalSum_sound (lo:=782) (hi:=812) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x782] at e
    omega
  by_cases h813 : y≤874
  · have e := intervalSum_sound (lo:=813) (hi:=874) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x813] at e
    omega
  by_cases h875 : y≤890
  · have e := intervalSum_sound (lo:=875) (hi:=890) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x875] at e
    omega
  by_cases h891 : y≤906
  · have e := intervalSum_sound (lo:=891) (hi:=906) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x891] at e
    omega
  by_cases h907 : y≤937
  · have e := intervalSum_sound (lo:=907) (hi:=937) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x907] at e
    omega
  by_cases h938 : y≤968
  · have e := intervalSum_sound (lo:=938) (hi:=968) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x938] at e
    omega
  by_cases h969 : y≤984
  · have e := intervalSum_sound (lo:=969) (hi:=984) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x969] at e
    omega
  by_cases h985 : y≤992
  · have e := intervalSum_sound (lo:=985) (hi:=992) (y:=y) (by omega) (by omega) 99
    rw [checkedHInterval99x985] at e
    omega
  have e := intervalSum_sound (lo:=993) (hi:=999) (y:=y) (by omega) (by omega) 99
  rw [checkedHInterval99x993] at e
  omega
theorem bound999 {y : Nat} (hy : y<1000) : sumAt y 999≤4007 := by
  by_cases h0 : y≤499
  · have e := intervalSum_sound (lo:=0) (hi:=499) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x0] at e
    omega
  by_cases h500 : y≤749
  · have e := intervalSum_sound (lo:=500) (hi:=749) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x500] at e
    omega
  by_cases h750 : y≤812
  · have e := intervalSum_sound (lo:=750) (hi:=812) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x750] at e
    omega
  by_cases h813 : y≤874
  · have e := intervalSum_sound (lo:=813) (hi:=874) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x813] at e
    omega
  by_cases h875 : y≤906
  · have e := intervalSum_sound (lo:=875) (hi:=906) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x875] at e
    omega
  by_cases h907 : y≤937
  · have e := intervalSum_sound (lo:=907) (hi:=937) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x907] at e
    omega
  by_cases h938 : y≤968
  · have e := intervalSum_sound (lo:=938) (hi:=968) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x938] at e
    omega
  by_cases h969 : y≤984
  · have e := intervalSum_sound (lo:=969) (hi:=984) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x969] at e
    omega
  by_cases h985 : y≤992
  · have e := intervalSum_sound (lo:=985) (hi:=992) (y:=y) (by omega) (by omega) 999
    rw [checkedHInterval999x985] at e
    omega
  have e := intervalSum_sound (lo:=993) (hi:=999) (y:=y) (by omega) (by omega) 999
  rw [checkedHInterval999x993] at e
  omega
theorem sharp_maxima : (∀ y, y<1000 → sumAt y 99≤2076 ∧ sumAt y 999≤4007) ∧
    sumAt 999 99=2076 ∧ sumAt 999 999=4007 :=
  ⟨fun _ h => ⟨bound99 h,bound999 h⟩,
    (point_segment 999 99).trans checkedHInterval99x999,
    (point_segment 999 999).trans checkedHInterval999x999⟩
#print axioms sharp_maxima

end A093811.ThreeDigitEnvelope
