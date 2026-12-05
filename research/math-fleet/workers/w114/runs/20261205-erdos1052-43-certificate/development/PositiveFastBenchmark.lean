import MathFleet.W114.PositiveBenchmarkData
import MathFleet.W114.PositiveFast

namespace MathFleet.W114.PositiveFastBenchmark

set_option maxRecDepth 131072 in
set_option maxHeartbeats 40000000 in
theorem actual_rows : (PositiveBenchmarkData.rows.all fun s =>
    PositiveFast.rowCheck s.b s.c s.D s.xs s.p s.cs) = true := by
  decide +kernel

end MathFleet.W114.PositiveFastBenchmark
