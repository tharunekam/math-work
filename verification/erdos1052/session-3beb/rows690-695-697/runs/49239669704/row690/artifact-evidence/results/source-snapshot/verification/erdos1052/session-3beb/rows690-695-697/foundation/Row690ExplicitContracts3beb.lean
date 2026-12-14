import lemmas.E1052Session3beb.Row690.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[161]? = some 7417 ∧
    _root_.WitegNumericInstructions.ordinaryCells[161]? = some 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary7417.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    7417 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary7417.accepted

example : (_root_.WitegForest.searchMode 7417 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary7417.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary7417.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary7417.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary7417.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary7417.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary7417.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary7417.closed
