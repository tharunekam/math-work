# A frequency condition for fixed-record triangles

For a positive ternary pair X,Y with |X|=|Y|+1, let M be the maximum
of X. Let k count the occurrences of M in X and r count their maximal
runs of consecutive occurrences. A triangle-avoiding winning fixed
record would require at least k+r entries of Y strictly below M.
In particular, at most k such entries suffice for an exact triangle,
regardless of their locations and the individual smaller heights.

W19MaximumRuns.necessary proves the inequality on the actual fixed-record
game. It also rules out an initial maximum. Each Y entry between consecutive
X entries must be below M if either neighboring X entry is maximal.
An edge leaving a maximal X entry pays for that entry. An edge entering a
new run from a smaller X entry pays for the run. These two charges use
different edges. W19MaximumRuns.frequencyTriangle removes the run count
from the hypothesis using the existence of at least one run.

For example, with five disjoint single-position maxima, avoidance would
require at least ten low Y entries. This statistic is necessary only;
enough low entries do not exhibit a winning triangle-avoiding game.
