theorem Green14H4BenchCbvAudit.leaf : ∀ c : Nat → Bool, _root_.Green14H4BenchCbv.NoRedTriples c →
    _root_.Green14H4BenchCbv.NoBlueRuns c → _root_.Green14H4BenchCbv.Compatible _root_.Green14H4BenchCbv.benchmarkState c → False :=
  _root_.Green14H4BenchCbv.leaf
