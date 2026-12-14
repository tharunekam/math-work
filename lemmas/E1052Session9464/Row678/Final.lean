import E1052Session9464.Streaming.Evaluator

/-!
# Exact original six-hole row 678

Original numeric verifier, certificate, and position:
the contributors credited in PureNumericDefault and
E1052H3Ced9.Remaining.SixHoles3593.

Streaming transfer: sess-20261214-0558-9464,
scope h3_sixholes3593_row678_stream_9464.

The original position, Boolean acceptance, and semantic closure statements
are retained literally. The only new finite calculation is testStream,
whose result is transferred by the proved universal literal equality.
-/

namespace E1052Session9464.Row678

open WitegForest WitegNumericInstructions WitegRejectedCover
open E1052Session9464.Streaming

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[8]? = some 3593 ∧
    sixHolesCells[8]? = some 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem streamAccepted : testStream .sixHoles 3593 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 3593 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39 = true :=
  (test_stream_eq .sixHoles 3593 0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39).symm.trans streamAccepted

theorem closed : (searchMode 3593 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052Session9464.Row678
