import lemmas.E1052Session3beb.Row755.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[52]? = some 4337 ∧
    _root_.WitegNumericInstructions.ordinaryCells[52]? = some 0x3aeeadd475d5ba8f460dfd77adf6d6f51fd7ff568030db5d1f7ffd5d4777d4006fadfddd75ff7ffea26ef5ea0ea3d7d407dbee8e8dfffd5abefabd5ef777d4006fb56fdd01df40747aed751bfbfaffed75dd7f6feb5fbf55fbf7ed5af5f5007df575b75ad6b5ebfed5b60eb77501d6d183aeb7daeac49d6b5aec1deb5f56b838fabeb5afabb777b7a003afabb6bad77aeba35defebfbfa03abeaeb7afebfadfff7f7ffdbeefedfefa0dda6f7def7fdbfef5683b1b475deedb7d7dab5b37 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary4337.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    4337 0x3aeeadd475d5ba8f460dfd77adf6d6f51fd7ff568030db5d1f7ffd5d4777d4006fadfddd75ff7ffea26ef5ea0ea3d7d407dbee8e8dfffd5abefabd5ef777d4006fb56fdd01df40747aed751bfbfaffed75dd7f6feb5fbf55fbf7ed5af5f5007df575b75ad6b5ebfed5b60eb77501d6d183aeb7daeac49d6b5aec1deb5f56b838fabeb5afabb777b7a003afabb6bad77aeba35defebfbfa03abeaeb7afebfadfff7f7ffdbeefedfefa0dda6f7def7fdbfef5683b1b475deedb7d7dab5b37 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary4337.accepted

example : (_root_.WitegForest.searchMode 4337 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary4337.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary4337.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary4337.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary4337.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary4337.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary4337.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary4337.closed
