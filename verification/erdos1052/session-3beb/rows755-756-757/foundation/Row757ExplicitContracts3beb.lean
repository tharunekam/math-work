import lemmas.E1052Session3beb.Row757.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[200]? = some 8609 ∧
    _root_.WitegNumericInstructions.ordinaryCells[200]? = some 0x6374007defdb56f7abdad80003feb5fa8ebdf5775007eb5bea3afb5d5d76eb75defabda9bb5dd77afb757dea03feb5f506fad6fababb57500063a8eba3ad75dab6ff7fdff6a03751aed4775bad7d5d5f5f5768fad001d6da0fab6bb5dad001da83b51d5d68376bbaeadda87d5d5bb5eb1d6ebbfd5f7d5ddfdf5bbbdeffbfeffb7fdff7dfdfd7576d476b7b1f7addabeb475776fbd5f6d6f7d75daedbeb5eedadd7f68ffb5af6d7dadb5d7af6efbd7778eef7ef7b7bfd5a031f6fb6fab5b36 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary8609.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    8609 0x6374007defdb56f7abdad80003feb5fa8ebdf5775007eb5bea3afb5d5d76eb75defabda9bb5dd77afb757dea03feb5f506fad6fababb57500063a8eba3ad75dab6ff7fdff6a03751aed4775bad7d5d5f5f5768fad001d6da0fab6bb5dad001da83b51d5d68376bbaeadda87d5d5bb5eb1d6ebbfd5f7d5ddfdf5bbbdeffbfeffb7fdff7dfdfd7576d476b7b1f7addabeb475776fbd5f6d6f7d75daedbeb5eedadd7f68ffb5af6d7dadb5d7af6efbd7778eef7ef7b7bfd5a031f6fb6fab5b36 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary8609.accepted

example : (_root_.WitegForest.searchMode 8609 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary8609.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary8609.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary8609.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary8609.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary8609.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary8609.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary8609.closed
