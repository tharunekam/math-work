import lemmas.E1052Session3beb.Row631.Assembly

/- Independent exact-type and axiom review by /root/lean_setup.
Session sess-20261214-0600-3beb. Original contract names and literals retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[244]? = some 9749 ∧
    _root_.WitegNumericInstructions.ordinaryCells[244]? = some 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary9749.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    9749 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary9749.accepted

example : (_root_.WitegForest.searchMode 9749 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary9749.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary9749.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary9749.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary9749.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary9749.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary9749.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary9749.closed
