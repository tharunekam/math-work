namespace W99.HighParts
open SevenHigh
private def next37H : List (List Nat × Nat) := [([47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 48), ([61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 62), ([73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 74), ([383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384), ([103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 74), ([61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem next37T : SevenHighGlobal.sharpCheck next37H 40 [37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 38 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 next37H 40 [37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 38) = true := by decide +kernel
theorem next37 {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 38 → False := by
  apply SevenHighGlobal.sharpSound C next37H _ 40 _ _ _ next37T
  exact cons (s6C C) (cons (s23C C) (cons (s37C C) (cons (s66C C) (cons (s68C C) (cons (s69C C) (cons (s70C C) (cons (s78C C) empty)))))))
theorem next43 {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 44 → False := s83C C
end W99.HighParts
