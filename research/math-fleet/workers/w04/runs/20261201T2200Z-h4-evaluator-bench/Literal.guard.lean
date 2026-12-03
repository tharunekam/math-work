theorem Green14H4BenchLiteralAudit.leaf : ∀ c : Nat → Bool, _root_.Green14H4BenchLiteral.NoRedTriples c →
    _root_.Green14H4BenchLiteral.NoBlueRuns c → _root_.Green14H4BenchLiteral.Compatible _root_.Green14H4BenchLiteral.benchmarkState c → False :=
  _root_.Green14H4BenchLiteral.leaf
