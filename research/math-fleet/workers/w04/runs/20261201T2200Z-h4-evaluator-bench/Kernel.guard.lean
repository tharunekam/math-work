theorem Green14H4BenchKernelAudit.leaf : ∀ c : Nat → Bool, _root_.Green14H4BenchKernel.NoRedTriples c →
    _root_.Green14H4BenchKernel.NoBlueRuns c → _root_.Green14H4BenchKernel.Compatible _root_.Green14H4BenchKernel.benchmarkState c → False :=
  _root_.Green14H4BenchKernel.leaf
