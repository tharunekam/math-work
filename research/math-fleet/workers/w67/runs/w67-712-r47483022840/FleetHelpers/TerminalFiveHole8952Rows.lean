prelude
import FleetHelpers.TerminalFiveHoleMatrix

namespace FleetHelpers.TerminalFiveHole8952
open FleetHelpers.TerminalFiveHoleMatrix FleetHelpers.WordSampling

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Rows reproduced from the selected sparse certificate, in its original order. -/
def rows : List Row := [
  -- Source row 2 (vertex forks 0 upper)
  ⟨0, 142857, 22⟩,
  -- Source row 18 (vertex forks 4 upper)
  ⟨1, 214286, 27⟩,
  -- Source row 26 (vertex forks 6 upper)
  ⟨2, 285714, 27⟩,
  -- Source row 42 (vertex forks 10 upper)
  ⟨3, 357143, 27⟩,
  -- Source row 57 (pair lower 0 2)
  ⟨4, 47619, -4⟩,
  -- Source row 75 (pair lower 0 8)
  ⟨5, 190476, -5⟩,
  -- Source row 81 (pair lower 0 10)
  ⟨6, 785714, -5⟩,
  -- Source row 183 (pair lower 4 6)
  ⟨7, 285714, -5⟩,
  -- Source row 195 (pair lower 4 10)
  ⟨8, 714286, -5⟩,
  -- Source row 228 (pair lower 6 8)
  ⟨9, 285714, -5⟩,
  -- Source row 234 (pair lower 6 10)
  ⟨10, 1000000, -5⟩,
  -- Source row 445 (induced cap 827)
  ⟨11, 47619, -9⟩,
  -- Source row 597 (induced cap 955)
  ⟨12, 190476, -17⟩,
  -- Source row 1661 (induced cap 7688)
  ⟨13, 190476, -2⟩,
  -- Source row 1733 (induced cap 7944)
  ⟨14, 47619, -5⟩,
  -- Source row 1791 (induced cap 7998)
  ⟨15, 95238, -48⟩,
  -- Source row 1953 (induced cap 8172)
  ⟨16, 23810, -50⟩]

end FleetHelpers.TerminalFiveHole8952
