import E1052Session9464.Streaming.Evaluator

/- Independent literal contracts for sess-20261214-0558-9464.
   Each statement is written directly, without reading the candidate's type. -/
namespace StreamingContract9464

theorem bound :
    ∀ (F : Nat → Nat → Bool) (c : _root_.WitegForest.Config)
      (L : Nat) (t : List Nat) (k : Nat),
      _root_.E1052Session9464.Streaming.shortRawStream F c L t k =
        _root_.WitegHotRun.shortRaw F c L t k :=
  @_root_.E1052Session9464.Streaming.shortRaw_stream_eq

theorem action_bound :
    ∀ (F : Nat → Nat → Bool) (price : Nat → _root_.WitegForest.Fraction)
      (c : _root_.WitegForest.Config) (s : _root_.WitegForest.State) (digit : Nat),
      _root_.E1052Session9464.Streaming.actionStream F price c s digit =
        _root_.WitegPricesRun.action F price c s digit :=
  @_root_.E1052Session9464.Streaming.action_stream_eq

theorem test_bound :
    ∀ (mode : _root_.WitegForest.Mode) (w cell : Nat),
      _root_.E1052Session9464.Streaming.testStream mode w cell =
        _root_.WitegNumericInstructions.test mode w cell :=
  @_root_.E1052Session9464.Streaming.test_stream_eq

end StreamingContract9464

#check @_root_.E1052Session9464.Streaming.shortRaw_stream_eq
#check @_root_.E1052Session9464.Streaming.action_stream_eq
#check @_root_.E1052Session9464.Streaming.test_stream_eq
#print axioms _root_.E1052Session9464.Streaming.shortRaw_stream_eq
#print axioms _root_.E1052Session9464.Streaming.action_stream_eq
#print axioms _root_.E1052Session9464.Streaming.test_stream_eq
#print axioms _root_.StreamingContract9464.bound
#print axioms _root_.StreamingContract9464.action_bound
#print axioms _root_.StreamingContract9464.test_bound
