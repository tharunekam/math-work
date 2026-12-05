import MathFleet.W114.ZeroThree

/- SPDX-License-Identifier: Apache-2.0
Four consecutive certificate nodes from Julian Ibarz (@julianibarz), PR #172928,
adapted to MathFleet.W114.ZeroThree.Valid on W114. The W406 reconstruction in
direct-four.json preserves the original factor order and dyadic charges.
-/

namespace MathFleet.W406.ZeroThreeDirect

open MathFleet.W114.ZeroThree

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem node846 :
    nodeTest 57853 18446744073709551616 [57853, 15607, 6007, 43, 13183]
      57854 19412085 274877906944 [28321, 1100785, 28321, 60614, 60614] = true := by
  decide +kernel

private theorem children846 :
    successorList 57853 18446744073709551616 [57853, 15607, 6007, 43, 13183]
      57854 = ([] : List (Nat × Nat × List Nat)) := by
  decide +kernel

private theorem valid846 :
    Valid 35 57853 18446744073709551616 [57853, 15607, 6007, 43, 13183] := by
  apply Valid.step node846
  intro s hs
  change s ∈ successorList 57853 18446744073709551616 [57853, 15607, 6007, 43, 13183] 57854 at hs
  rw [children846] at hs
  cases hs

private theorem node845 :
    nodeTest 28927 9223372036854775808 [28927, 13183, 43, 6007, 15607]
      57854 13509903 274877906944 [593906, 60614, 60614, 40693, 1100785] = true := by
  decide +kernel

private theorem children845 :
    successorList 28927 9223372036854775808 [28927, 13183, 43, 6007, 15607]
      57854 = ([(57853, 18446744073709551616, [57853, 15607, 6007, 43, 13183])] : List (Nat × Nat × List Nat)) := by
  decide +kernel

private theorem valid845 :
    Valid 36 28927 9223372036854775808 [28927, 13183, 43, 6007, 15607] := by
  apply Valid.step node845
  intro s hs
  change s ∈ successorList 28927 9223372036854775808 [28927, 13183, 43, 6007, 15607] 57854 at hs
  rw [children845] at hs
  cases hs with
  | head => exact valid846
  | tail _ impossible => cases impossible

private theorem node844 :
    nodeTest 15607 36028797018963968 [15607, 6007, 113, 43, 13183]
      28928 8401357 137438953472 [550393, 32719, 1767886, 1767886, 32719] = true := by
  decide +kernel

private theorem children844 :
    successorList 15607 36028797018963968 [15607, 6007, 113, 43, 13183]
      28928 = ([(28927, 9223372036854775808, [28927, 13183, 43, 6007, 15607])] : List (Nat × Nat × List Nat)) := by
  decide +kernel

private theorem valid844 :
    Valid 37 15607 36028797018963968 [15607, 6007, 113, 43, 13183] := by
  apply Valid.step node844
  intro s hs
  change s ∈ successorList 15607 36028797018963968 [15607, 6007, 113, 43, 13183] 28928 at hs
  rw [children844] at hs
  cases hs with
  | head => exact valid845
  | tail _ impossible => cases impossible

private theorem node843 :
    nodeTest 13183 4503599627370496 [13183, 1951, 43, 113, 6007]
      15608 4939617 68719476736 [27824, 550360, 27824, 4751399, 27824] = true := by
  decide +kernel

private theorem children843 :
    successorList 13183 4503599627370496 [13183, 1951, 43, 113, 6007]
      15608 = ([(15607, 36028797018963968, [15607, 6007, 113, 43, 13183])] : List (Nat × Nat × List Nat)) := by
  decide +kernel

/-- The complete four-state subtree rooted at the 38th remaining level. -/
theorem valid843 :
    Valid 38 13183 4503599627370496 [13183, 1951, 43, 113, 6007] := by
  apply Valid.step node843
  intro s hs
  change s ∈ successorList 13183 4503599627370496 [13183, 1951, 43, 113, 6007] 15608 at hs
  rw [children843] at hs
  cases hs with
  | head => exact valid844
  | tail _ impossible => cases impossible

#print axioms valid843

end MathFleet.W406.ZeroThreeDirect
