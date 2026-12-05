import MathFleet.W114.PositiveGenerated
import MathFleet.W114.PositiveBenchmarkData

namespace MathFleet.W114.PositiveGeneratedBenchmark

set_option maxRecDepth 131072 in
set_option maxHeartbeats 40000000 in
theorem actual_rows : (PositiveBenchmarkData.rows.all fun s =>
    PositiveGenerated.rowCheck s.b s.c s.D s.xs s.p &&
      decide (PositiveGenerated.children s.b s.c s.D s.xs s.p.cutoff = s.cs)) = true := by
  decide +kernel

end MathFleet.W114.PositiveGeneratedBenchmark
