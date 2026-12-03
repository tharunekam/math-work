theorem Green14H4BenchFastLiteralAudit.leaf : ∀ c : Nat → Bool, _root_.Green14H4BenchFastLiteral.NoRedTriples c →
    _root_.Green14H4BenchFastLiteral.NoBlueRuns c → _root_.Green14H4BenchFastLiteral.Compatible _root_.Green14H4BenchFastLiteral.benchmarkState c → False :=
  _root_.Green14H4BenchFastLiteral.leaf
