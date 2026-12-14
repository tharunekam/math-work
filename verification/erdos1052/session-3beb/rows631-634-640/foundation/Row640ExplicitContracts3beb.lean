import lemmas.E1052Session3beb.Row640.Assembly

/- Independent exact-type and axiom review by /root/lean_setup.
Session sess-20261214-0600-3beb. Original contract names and literals retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[727]? = some 21841 ∧
    _root_.WitegNumericInstructions.ordinaryCells[727]? = some 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary21841.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    21841 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary21841.accepted

example : (_root_.WitegForest.searchMode 21841 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary21841.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary21841.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary21841.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary21841.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary21841.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary21841.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary21841.closed
