import FiniteLicensePilot
import FiniteLicenses03_06
import FiniteLicenses07_10
import FiniteLicenses11_14
import FiniteLicenses15_18
import FiniteLicenses19_22
import FiniteLicenses23_26
import FiniteLicenses27_30
import FiniteLicenses31_34
import FiniteLicenses35_38
import Mathlib.Tactic.IntervalCases

namespace MO121687.FiniteGrid
theorem complete_coverage (g : ℕ) (hg : 2≤g) (hmax : g<40) : groupOK g=true := by
  interval_cases g
  · exact groupOK_2
  · exact groupOK_3
  · exact groupOK_4
  · exact groupOK_5
  · exact groupOK_6
  · exact groupOK_7
  · exact groupOK_8
  · exact groupOK_9
  · exact groupOK_10
  · exact groupOK_11
  · exact groupOK_12
  · exact groupOK_13
  · exact groupOK_14
  · exact groupOK_15
  · exact groupOK_16
  · exact groupOK_17
  · exact groupOK_18
  · exact groupOK_19
  · exact groupOK_20
  · exact groupOK_21
  · exact groupOK_22
  · exact groupOK_23
  · exact groupOK_24
  · exact groupOK_25
  · exact groupOK_26
  · exact groupOK_27
  · exact groupOK_28
  · exact groupOK_29
  · exact groupOK_30
  · exact groupOK_31
  · exact groupOK_32
  · exact groupOK_33
  · exact groupOK_34
  · exact groupOK_35
  · exact groupOK_36
  · exact groupOK_37
  · exact groupOK_38
  · exact groupOK_39

end MO121687.FiniteGrid
