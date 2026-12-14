import lemmas.E1052SessionA4gm.Row702.Accepted

/-!
# Independent literal contracts for original packet row702

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row702.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[403]? = some 13697 ∧
    WitegNumericInstructions.ordinaryCells[403]? = some
      0x3ed6c0075d1da06fda3adebdaffabbd41efbed77aa3affab6f7f7fbfdbea00fbfea00edefa8fbeaeb6800f41e8deaf5ff6add7fd5f5affffaf56eaf5ed00001bd7dbabb5b5b1debeef683ed76b7d75d63b6eadd75ddaebd6faf5ef55f7d41feffaebaed751babaf76ffb5ed75ddbdebdeedff6fb1daf5d7af5ebd6ebd7beef7d5d476b1e8fb5ff6dd5f56ed31 :=
  E1052SessionA4gm.Row702.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 13697
      0x3ed6c0075d1da06fda3adebdaffabbd41efbed77aa3affab6f7f7fbfdbea00fbfea00edefa8fbeaeb6800f41e8deaf5ff6add7fd5f5affffaf56eaf5ed00001bd7dbabb5b5b1debeef683ed76b7d75d63b6eadd75ddaebd6faf5ef55f7d41feffaebaed751babaf76ffb5ed75ddbdebdeedff6fb1daf5d7af5ebd6ebd7beef7d5d476b1e8fb5ff6dd5f56ed31 = true :=
  E1052SessionA4gm.Row702.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 13697 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row702.closed

end E1052SessionA4gm.Row702.ExpectedTypes

#print axioms E1052SessionA4gm.Row702.position
#print axioms E1052SessionA4gm.Row702.accepted
#print axioms E1052SessionA4gm.Row702.closed
#print axioms E1052SessionA4gm.Row702.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row702.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row702.ExpectedTypes.literal_semantic_closure
