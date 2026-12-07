prelude
import FleetHelpers.TerminalFiveHoleMatrix

namespace FleetHelpers.TerminalFiveHole7758
open FleetHelpers.TerminalFiveHoleMatrix FleetHelpers.WordSampling

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Rows reproduced from the selected sparse certificate, in its original order. -/
def rows : List Row := [
  -- Source row 6 (vertex forks 1 upper)
  ⟨0, 64103, 22⟩,
  -- Source row 11 (vertex forks 2 lower)
  ⟨1, 16026, -29⟩,
  -- Source row 14 (vertex forks 3 upper)
  ⟨2, 187179, 27⟩,
  -- Source row 22 (vertex forks 5 upper)
  ⟨3, 150641, 27⟩,
  -- Source row 30 (vertex forks 7 upper)
  ⟨4, 584615, 27⟩,
  -- Source row 93 (pair lower 1 3)
  ⟨5, 66880, -2⟩,
  -- Source row 105 (pair lower 1 7)
  ⟨6, 738462, -5⟩,
  -- Source row 129 (pair lower 2 5)
  ⟨7, 43590, -4⟩,
  -- Source row 153 (pair lower 3 4)
  ⟨8, 15491, -5⟩,
  -- Source row 156 (pair lower 3 5)
  ⟨9, 203846, -5⟩,
  -- Source row 162 (pair lower 3 7)
  ⟨10, 853846, -5⟩,
  -- Source row 207 (pair lower 5 7)
  ⟨11, 1000000, -5⟩,
  -- Source row 296 (induced cap 30)
  ⟨12, 5021, -1⟩,
  -- Source row 305 (source count 71)
  ⟨13, 28846, -1⟩,
  -- Source row 323 (source count 90)
  ⟨14, 51068, -1⟩,
  -- Source row 333 (induced cap 94)
  ⟨15, 37821, -3⟩,
  -- Source row 348 (source count 113)
  ⟨16, 28846, -1⟩,
  -- Source row 358 (induced cap 118)
  ⟨17, 41026, -2⟩,
  -- Source row 365 (induced cap 121)
  ⟨18, 57692, -3⟩,
  -- Source row 380 (induced cap 127)
  ⟨19, 9615, -9⟩,
  -- Source row 404 (source count 4122)
  ⟨20, 30128, -1⟩,
  -- Source row 422 (source count 4163)
  ⟨21, 230769, -1⟩,
  -- Source row 796 (induced cap 7262)
  ⟨22, 6410, -20⟩,
  -- Source row 1368 (source count 6912)
  ⟨23, 28846, -1⟩,
  -- Source row 1498 (induced cap 7006)
  ⟨24, 28846, -36⟩,
  -- Source row 1709 (induced cap 8065)
  ⟨25, 41026, -10⟩,
  -- Source row 1715 (induced cap 8068)
  ⟨26, 57692, -10⟩,
  -- Source row 1749 (induced cap 8093)
  ⟨27, 67949, -48⟩,
  -- Source row 1789 (induced cap 8153)
  ⟨28, 31410, -48⟩,
  -- Source row 1813 (induced cap 8165)
  ⟨29, 13462, -48⟩,
  -- Source row 1821 (induced cap 8177)
  ⟨30, 41026, -48⟩,
  -- Source row 1827 (induced cap 8180)
  ⟨31, 26923, -48⟩]

end FleetHelpers.TerminalFiveHole7758
