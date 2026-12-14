import lemmas.E1052Session3beb.Row640.Assembly

open WitegForest WitegNumericInstructions WitegRejectedCover

example : ordinaryRows[727]? = some 21841 ∧
    ordinaryCells[727]? = some 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34 :=
  E1052H3Ced9.Remaining.Ordinary21841.position

example : test .ordinary 21841 0x3b5c00000741b75880010278ff7fd401e8ffff7fffdff7fd4eaebd7d7befaffffbfffeea0fb683bb5f6f7d5f6d7df5aea0c0d80dbed41de8eeb6fdbf6edbb7faffb57575baf7d683ad75d7dbedfb7aeeb5bdbeddfb7bfeaebdb5d46fbfd7abbb7df7d7aeef77bdf568ed7db6b5b34 = true :=
  E1052H3Ced9.Remaining.Ordinary21841.accepted

example : (searchMode 21841 53 .ordinary).unresolved = 0 :=
  E1052H3Ced9.Remaining.Ordinary21841.closed

#print axioms E1052H3Ced9.Remaining.Ordinary21841.position
#print axioms E1052H3Ced9.Remaining.Ordinary21841.accepted
#print axioms E1052H3Ced9.Remaining.Ordinary21841.closed
