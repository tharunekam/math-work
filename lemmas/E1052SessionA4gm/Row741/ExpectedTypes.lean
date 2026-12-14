import lemmas.E1052SessionA4gm.Row741.Accepted

/-!
# Independent literal contracts for original packet row741

Prepared by sess-20261214-0603-a4gm. These contract sources are not evidence
of successful compilation; the independent receipt records that gate.
The unchanged original certificate is written in full in both statements.
No candidate cell alias, inferred type or replacement test defines a goal.
-/

namespace E1052SessionA4gm.Row741.ExpectedTypes

theorem literal_position :
    WitegRejectedCover.ordinaryRows[589]? = some 18481 ∧
    WitegNumericInstructions.ordinaryCells[589]? = some
      0x3fbfbb5f6b00776bb7beafb6befad1aeb1d6d1ed63d6d6ed47d41ff6ac1ff6adebdb6fdab7affbfeabbabaeddb5adf5f5075da000306375f57befbf7abada3ac00060c6eb7befbf7ab41d7d6d77a8031ba36ffb56bef77bfed5bdf563776fab7daebad76f6d76f1d1fab5d6eaddafabbfd5b8ddbc71d6eb76b756ed7d5f56dbeff6800818df5d7d5debaf7aedefab077beaebbdadf7f77f6dfff7fb7d83777bbdf56836dda3b5ddb7edbab5b2f :=
  E1052SessionA4gm.Row741.position

theorem literal_original_acceptance :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 18481
      0x3fbfbb5f6b00776bb7beafb6befad1aeb1d6d1ed63d6d6ed47d41ff6ac1ff6adebdb6fdab7affbfeabbabaeddb5adf5f5075da000306375f57befbf7abada3ac00060c6eb7befbf7ab41d7d6d77a8031ba36ffb56bef77bfed5bdf563776fab7daebad76f6d76f1d1fab5d6eaddafabbfd5b8ddbc71d6eb76b756ed7d5f56dbeff6800818df5d7d5debaf7aedefab077beaebbdadf7f77f6dfff7fb7d83777bbdf56836dda3b5ddb7edbab5b2f = true :=
  E1052SessionA4gm.Row741.accepted

theorem literal_semantic_closure :
    (WitegForest.searchMode 18481 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionA4gm.Row741.closed

end E1052SessionA4gm.Row741.ExpectedTypes

#print axioms E1052SessionA4gm.Row741.position
#print axioms E1052SessionA4gm.Row741.accepted
#print axioms E1052SessionA4gm.Row741.closed
#print axioms E1052SessionA4gm.Row741.ExpectedTypes.literal_position
#print axioms E1052SessionA4gm.Row741.ExpectedTypes.literal_original_acceptance
#print axioms E1052SessionA4gm.Row741.ExpectedTypes.literal_semantic_closure
