import lemmas.E1052Session3beb.Row631.Assembly

open WitegForest WitegNumericInstructions WitegRejectedCover

example : ordinaryRows[244]? = some 9749 ∧
    ordinaryCells[244]? = some 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 :=
  E1052H3Ced9.Remaining.Ordinary9749.position

example : test .ordinary 9749 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 = true :=
  E1052H3Ced9.Remaining.Ordinary9749.accepted

example : (searchMode 9749 53 .ordinary).unresolved = 0 :=
  E1052H3Ced9.Remaining.Ordinary9749.closed

#print axioms E1052H3Ced9.Remaining.Ordinary9749.position
#print axioms E1052H3Ced9.Remaining.Ordinary9749.accepted
#print axioms E1052H3Ced9.Remaining.Ordinary9749.closed
