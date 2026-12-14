import lemmas.E1052Session3beb.Row737.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[274]? = some 10597 ∧
    _root_.WitegNumericInstructions.ordinaryCells[274]? = some 0x3eb6803077fd6ffd7a8f5edf777fd7513e80273bf5ffff5ffff5ac018fab68dd603febfeb5d7afbf75d5fefeffb7d75f51b77bdfdf6bfffef5bdebefb5ebb5bd63eb7fb7a00ffbfeafdbdf57568675d7fffdffff55b1bfffd5ed1db683c7beaf51dada37571f51efab7dbac746fabd5efb7bd07fffa803776bddbbb7d7beaeef5ddbbbefabd77f7fb7bfec1d7577abdf7bfedff7ab46faba0f407a0fab7476d7d5f76faead7d5f6d2f :=
  @_root_.E1052H3Ced9.Remaining.Ordinary10597.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    10597 0x3eb6803077fd6ffd7a8f5edf777fd7513e80273bf5ffff5ffff5ac018fab68dd603febfeb5d7afbf75d5fefeffb7d75f51b77bdfdf6bfffef5bdebefb5ebb5bd63eb7fb7a00ffbfeafdbdf57568675d7fffdffff55b1bfffd5ed1db683c7beaf51dada37571f51efab7dbac746fabd5efb7bd07fffa803776bddbbb7d7beaeef5ddbbbefabd77f7fb7bfec1d7577abdf7bfedff7ab46faba0f407a0fab7476d7d5f76faead7d5f6d2f = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary10597.accepted

example : (_root_.WitegForest.searchMode 10597 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary10597.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary10597.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary10597.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary10597.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary10597.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary10597.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary10597.closed
