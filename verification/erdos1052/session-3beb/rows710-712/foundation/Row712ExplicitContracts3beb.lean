import lemmas.E1052Session3beb.Row712.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[39]? = some 4001 ∧
    _root_.WitegNumericInstructions.ordinaryCells[39]? = some 0x780000faf47d6dd07b6e8eba03e8fafb5b1b5baeef7a83bababeedb751dafbd68f7d5dd7dd7fffdffff7fffda837f7fdff7fd5eddf7dafab007d7fff77fffbfffeffffaa3faffffbfffeffffb56fd1fafadf7dbebed5d75ff57db4000007afaeaffebbab063ad7bab1efa800e8fad75ff501ddd5f563df5dd7775dd7dadafbdf5f6ac76beaeedf77aeef77bdf568ed7db6b5b33 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary4001.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    4001 0x780000faf47d6dd07b6e8eba03e8fafb5b1b5baeef7a83bababeedb751dafbd68f7d5dd7dd7fffdffff7fffda837f7fdff7fd5eddf7dafab007d7fff77fffbfffeffffaa3faffffbfffeffffb56fd1fafadf7dbebed5d75ff57db4000007afaeaffebbab063ad7bab1efa800e8fad75ff501ddd5f563df5dd7775dd7dadafbdf5f6ac76beaeedf77aeef77bdf568ed7db6b5b33 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary4001.accepted

example : (_root_.WitegForest.searchMode 4001 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary4001.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary4001.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary4001.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary4001.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary4001.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary4001.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary4001.closed
