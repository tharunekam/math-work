import lemmas.E1052Session3beb.Row710.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[354]? = some 12589 ∧
    _root_.WitegNumericInstructions.ordinaryCells[354]? = some 0x1fbf57ff7ff563fffeb58fb7abffefeaddef7df7d775db7ac007da3ddbeaeb7abafd757abac6f5b5eed04f4f7ed7fd475dada3007475f5bd63bb5d4f6bfead7db077ed6f7def7a0f501ff5e80e3b5ddaeff5dfeb5fd5eadd6df6b6faf1efbaf7de8eb758d7a3db77bdf7df5fdbefb5efbd7f5dfff7ffedeffb1b6ddb7efbfedff7ab413d51bba3b76b6baebed7ddbebab5b2b :=
  @_root_.E1052H3Ced9.Remaining.Ordinary12589.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    12589 0x1fbf57ff7ff563fffeb58fb7abffefeaddef7df7d775db7ac007da3ddbeaeb7abafd757abac6f5b5eed04f4f7ed7fd475dada3007475f5bd63bb5d4f6bfead7db077ed6f7def7a0f501ff5e80e3b5ddaeff5dfeb5fd5eadd6df6b6faf1efbaf7de8eb758d7a3db77bdf7df5fdbefb5efbd7f5dfff7ffedeffb1b6ddb7efbfedff7ab413d51bba3b76b6baebed7ddbebab5b2b = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary12589.accepted

example : (_root_.WitegForest.searchMode 12589 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary12589.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary12589.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary12589.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary12589.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary12589.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary12589.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary12589.closed
