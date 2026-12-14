import lemmas.E1052Session3beb.Row740.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[130]? = some 6637 ∧
    _root_.WitegNumericInstructions.ordinaryCells[130]? = some 0x7dae831eed1fae8fd7dfffd401d6bac01df51adadf5007daebbeafadadd75b7b001fabb5b800ed6d7aed69b6036ebbefbd4631f6d6ddf57edd5f7eac7fa3d5e8debbb58faeff5756e809d689d68fbf6badf5f7d6bb5beff5f580ed5bf57bf7ed75ebfeafaebed0077dd75b7f5f5affdd5b1befad1d6d1beaeec7adf6b7df75db41ddd6f77c7adf6b7df77f7dffefebffed7f6f7eef5ddeed1bdbf6ddef7bdf7fab40768eefb5f6fb6fab5b31 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary6637.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    6637 0x7dae831eed1fae8fd7dfffd401d6bac01df51adadf5007daebbeafadadd75b7b001fabb5b800ed6d7aed69b6036ebbefbd4631f6d6ddf57edd5f7eac7fa3d5e8debbb58faeff5756e809d689d68fbf6badf5f7d6bb5beff5f580ed5bf57bf7ed75ebfeafaebed0077dd75b7f5f5affdd5b1befad1d6d1beaeec7adf6b7df75db41ddd6f77c7adf6b7df77f7dffefebffed7f6f7eef5ddeed1bdbf6ddef7bdf7fab40768eefb5f6fb6fab5b31 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary6637.accepted

example : (_root_.WitegForest.searchMode 6637 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary6637.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary6637.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary6637.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary6637.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary6637.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary6637.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary6637.closed
