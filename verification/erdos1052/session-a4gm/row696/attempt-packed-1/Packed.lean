import lemmas.E1052SessionA4gm.ScanBridge

/-!
# Original ordinary row 594 (base 18593), packet 696

Original verifier and certificates retain all inherited Witeg/d425/324f/ced9
credits. Exact packed bridge and this replay: sess-20261214-0603-a4gm.
The literal below is unchanged from source 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
-/

namespace E1052SessionA4gm.Row696

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x1800902780378efdf9dfffc7fffbfffffffea3d47fdffff51835df7efdfaa000c1b1eb68edb7676ebbea3afefbedeaeeb5ebd7d56f580003adb40637bfe368c759efbfeaef7d5ffbfab430dd1d7d78dfffeffbfffeffbfffeffffd56d8ed01dada369eedef41bbfd63e3dedebfeaeaf7aefac7bd6d7bfbfdbdff63fdf7fdbfef5683d6fbbebab5b2f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[594]? = some 18593 ∧
    ordinaryCells[594]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem packedAccepted : E1052H3Ced9.PackedWorklist.test .ordinary 18593 cell = true :=
  by decide +kernel

theorem accepted : WitegNumericInstructions.test .ordinary 18593 cell = true :=
  original_test_of_packed_worklist_test .ordinary 18593 cell packedAccepted

theorem closed : (searchMode 18593 53 .ordinary).unresolved = 0 :=
  WitegNumericInstructions.single .ordinary 18593 cell accepted

end E1052SessionA4gm.Row696
