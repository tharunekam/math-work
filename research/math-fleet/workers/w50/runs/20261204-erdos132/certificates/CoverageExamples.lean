module
public import CoverageCore
public section

namespace Erdos132.Coverage

theorem sample_4_0 : Valid 4 4 (by decide) 0 0 1026820715880382464 := by decide
#print axioms sample_4_0

theorem sample_4_1 : Valid 4 4 (by decide) 1024 1 1026820715312185345 := by decide
#print axioms sample_4_1

theorem sample_5_0 : Valid 4 5 (by decide) 0 16384 1026820716148817920 := by decide
#print axioms sample_5_0

theorem sample_5_1 : Valid 5 5 (by decide) 272 16448 1026820720461611040 := by decide
#print axioms sample_5_1

theorem sample_5_27 : Valid 5 5 (by decide) 786404 90304 121597203377816075 := by decide
#print axioms sample_5_27

theorem sample_10_0 : Valid 4 10 (by decide) 0 41756523857366033469831312 1026820717490995200 := by decide
#print axioms sample_10_0

theorem sample_10_1 : Valid 5 10 (by decide) 682660 41756523857366033469896848 891712732932538569 := by decide
#print axioms sample_10_1

end Erdos132.Coverage
