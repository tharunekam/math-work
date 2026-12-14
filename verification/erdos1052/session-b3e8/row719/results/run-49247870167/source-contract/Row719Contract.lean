import lemmas.E1052SessionB3e8.Row719.Final

/-!
Independent literal contract for original E1052 H3 packet719.
Session sess-20261214-0606-b3e8.
Types are transcribed from original CellOrdinary7717 at61fa3e9.
The original search/certificate and f2f3/7a76 authorship are preserved.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.Row719Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[171]? = some 7717 ∧
      WitegNumericInstructions.ordinaryCells[171]? = some
        0xf01d777df7d47b7d776bea0ebd1d71d776eff575dbeffba83eed7fdff7fdabfffeffffab6fabb5f576800ed63b5bb0001d01d1d70001c04eeffff8ebfff8efffeffffaffffbfffeffffbfffeffffb5fdfd5f6b00000000000000768ebac0000000740004ed4f5b6ebb740004ed6dbae813ff813f77cffff57fffffffdffffffff7fffffffdab77a8fab7b7bd777bef7d5a37db6b5b35 :=
  E1052SessionB3e8.Row719.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 7717
        0xf01d777df7d47b7d776bea0ebd1d71d776eff575dbeffba83eed7fdff7fdabfffeffffab6fabb5f576800ed63b5bb0001d01d1d70001c04eeffff8ebfff8efffeffffaffffbfffeffffbfffeffffb5fdfd5f6b00000000000000768ebac0000000740004ed4f5b6ebb740004ed6dbae813ff813f77cffff57fffffffdffffffff7fffffffdab77a8fab7b7bd777bef7d5a37db6b5b35 = true :=
  E1052SessionB3e8.Row719.accepted

theorem closed_exact :
    (WitegForest.searchMode 7717 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB3e8.Row719.closed

end E1052SessionB3e8.Row719Review
