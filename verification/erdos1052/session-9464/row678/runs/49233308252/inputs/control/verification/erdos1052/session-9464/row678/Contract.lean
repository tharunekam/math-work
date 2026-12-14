import E1052Session9464.Row678.Final

/- Literal original row contracts for sess-20261214-0558-9464.
   Packet index 678, original six-hole index 8, base 3593.
   The original source is retained as an uncompiled, hash-bound reference. -/
namespace Row678Contract9464

theorem position_bound :
    _root_.WitegRejectedCover.sixHoleRows[8]? = some 3593 ∧
      _root_.WitegNumericInstructions.sixHolesCells[8]? =
        some 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 :=
  @_root_.E1052Session9464.Row678.position

theorem accepted_bound :
    _root_.WitegNumericInstructions.test _root_.WitegForest.Mode.sixHoles
      3593 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 = true :=
  @_root_.E1052Session9464.Row678.accepted

theorem closed_bound :
    (_root_.WitegForest.searchMode 3593 53 _root_.WitegForest.Mode.sixHoles).unresolved = 0 :=
  @_root_.E1052Session9464.Row678.closed

end Row678Contract9464

#check @_root_.E1052Session9464.Row678.position
#check @_root_.E1052Session9464.Row678.accepted
#check @_root_.E1052Session9464.Row678.closed
#print axioms _root_.E1052Session9464.Row678.position
#print axioms _root_.E1052Session9464.Row678.streamAccepted
#print axioms _root_.E1052Session9464.Row678.accepted
#print axioms _root_.E1052Session9464.Row678.closed
#print axioms _root_.Row678Contract9464.position_bound
#print axioms _root_.Row678Contract9464.accepted_bound
#print axioms _root_.Row678Contract9464.closed_bound
