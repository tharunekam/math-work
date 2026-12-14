import lemmas.E1052Session3beb.Row697.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[359]? = some 12689 ∧
    _root_.WitegNumericInstructions.ordinaryCells[359]? = some 0x1eb6bb1dafbdbeac01d75ff5ed776d7fdfff51f57ebb7d5daebbf7777eefbf5df7dfeaf56ee803a000277740741baddfe021c19eff8ff7fdff5746baba3b5de3bc0768f7d5f7fabad800faeb7df68813c7faa7afbeaed4f5f6bbafaba03f5ff7fdd5d75bb41fdaed6d1b7b7aef7d5bdeb7defedbbdf7aeef7bdbefdefbfd5a0307afb5adfb6fab5b2c :=
  @_root_.E1052H3Ced9.Remaining.Ordinary12689.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    12689 0x1eb6bb1dafbdbeac01d75ff5ed776d7fdfff51f57ebb7d5daebbf7777eefbf5df7dfeaf56ee803a000277740741baddfe021c19eff8ff7fdff5746baba3b5de3bc0768f7d5f7fabad800faeb7df68813c7faa7afbeaed4f5f6bbafaba03f5ff7fdd5d75bb41fdaed6d1b7b7aef7d5bdeb7defedbbdf7aeef7bdbefdefbfd5a0307afb5adfb6fab5b2c = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary12689.accepted

example : (_root_.WitegForest.searchMode 12689 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary12689.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary12689.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary12689.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary12689.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary12689.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary12689.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary12689.closed
