import lemmas.E1052Session3beb.Row756.Assembly

/- Independent exact literal contracts, derived from the frozen original source.
Session sess-20261214-0600-3beb. Original names, table indices and values retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

example : _root_.WitegRejectedCover.ordinaryRows[433]? = some 14537 ∧
    _root_.WitegNumericInstructions.ordinaryCells[433]? = some 0x3eaebfbbfaeadb7d47abd1dbea37a9d7efdfbf547bf7df6fdf7bd5daf56faadba003adbdadbdeb7bf6a37beeb7f68375d6c63f6af5eb7f7b41f7ed6809ebaeaedd7eb6b5eabae3bfbf7bd5ed58fabefdad7b603b5fadd1dbadafbeaed7db5df5adf576fab6eaeff7fd7fdabb5dad768003bd68fad1d8fad1d8e0036fabbb5f7beafbd7756d6dd6d1f56f63ebf5ddadf57f7fb6ef7debbbdfb7def7beff57fda803efbed7aeb5f7feaeb7db5baeed6fa8edb756c1d68ddfb6fabef56ed34 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary14537.position

example : _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.ordinary
    14537 0x3eaebfbbfaeadb7d47abd1dbea37a9d7efdfbf547bf7df6fdf7bd5daf56faadba003adbdadbdeb7bf6a37beeb7f68375d6c63f6af5eb7f7b41f7ed6809ebaeaedd7eb6b5eabae3bfbf7bd5ed58fabefdad7b603b5fadd1dbadafbeaed7db5df5adf576fab6eaeff7fd7fdabb5dad768003bd68fad1d8fad1d8e0036fabbb5f7beafbd7756d6dd6d1f56f63ebf5ddadf57f7fb6ef7debbbdfb7def7beff57fda803efbed7aeb5f7feaeb7db5baeed6fa8edb756c1d68ddfb6fabef56ed34 = true :=
  @_root_.E1052H3Ced9.Remaining.Ordinary14537.accepted

example : (_root_.WitegForest.searchMode 14537 53
    _root_.WitegForest.Mode.ordinary).unresolved = 0 :=
  @_root_.E1052H3Ced9.Remaining.Ordinary14537.closed

set_option pp.all true
#check @_root_.E1052H3Ced9.Remaining.Ordinary14537.position
#check @_root_.E1052H3Ced9.Remaining.Ordinary14537.accepted
#check @_root_.E1052H3Ced9.Remaining.Ordinary14537.closed
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary14537.position
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary14537.accepted
#print axioms _root_.E1052H3Ced9.Remaining.Ordinary14537.closed
