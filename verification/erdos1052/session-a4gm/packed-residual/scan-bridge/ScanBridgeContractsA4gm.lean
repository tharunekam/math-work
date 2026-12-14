import lemmas.E1052SessionA4gm.ScanBridge

example (P : Nat → Nat → Bool) (price : Nat → WitegForest.Fraction)
    (c : WitegForest.Config) (fuel : Nat)
    (pending : List (Nat × Option WitegForest.State)) (word : Nat) :
    E1052H3Ced9.PackedWorklist.scan P price c (fuel + 1) pending word = true ↔
      E1052SessionA4gm.packedAdvance P price c fuel pending word = some ([], 0) :=
  E1052SessionA4gm.scan_iff_packedAdvance P price c fuel pending word

example (mode : WitegForest.Mode) (w cell : Nat)
    (h : E1052H3Ced9.PackedWorklist.test mode w cell = true) :
    WitegNumericInstructions.test mode w cell = true :=
  E1052SessionA4gm.original_test_of_packed_worklist_test mode w cell h

#print axioms E1052SessionA4gm.scan_iff_packedAdvance
#print axioms E1052SessionA4gm.original_test_of_packed_worklist_test
