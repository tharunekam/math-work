# Monotone whole-direction moves can miss the global Q4 maximum

Among the 456 labeled square-free 21-edge subgraphs with a prescribed empty square, **288 cannot reach any 24-edge graph** by a sequence of whole-direction replacements in which the number of retained edges never decreases and all graphs after the first are covered. Here covered means that all 24 coordinate squares have at least one retained edge. In fact the same 288 starts fail even if intermediate empty faces are allowed. The latter follows because all covered paths are also allowed in the unrestricted search, and the two searches give the same number of unreachable starts.

| Minimum number of moves to 24 | Covered after the initial graph | Empty intermediate faces allowed |
|---:|---:|---:|
| No monotone route | 288 | 288 |
| 2 | 8 | 8 |
| 3 | 0 | 16 |
| 4 | 64 | 56 |
| 5 | 32 | 56 |
| 6 | 64 | 32 |

Every one of the 456 initial graphs can still reach a covered graph with strictly more than 21 edges. The obstruction concerns continuing monotonically to the global optimum. It does not concern sequences that temporarily sacrifice edges, replace multiple directions at once, or have a different starting edge count.

## Exact reachability check

Every four-cycle-free graph in Q4 has at most 24 edges by summing the upper bound of three edges on each square. At 24 edges, the eight missing edges hit each square exactly once. They form a perfect matching because any two missing incident edges would lie on a common square. The checker enumerates every perfect matching by choosing the partner of the least remaining vertex, then retains precisely those satisfying the one-per-square test. This recovers all eight possible terminal graphs.

A reverse breadth-first search starts from these eight graphs. For every visited graph it replaces each of the four direction masks in turn by all 256 possible choices. A predecessor must be square-free, have between 21 and the current number of edges, and satisfy the selected coverage condition. The move relation for a fixed direction is reversible, so the search returns exactly the possible successors of a monotone forward path to 24 and their shortest distances. For each of the 456 initial masks the checker tries all legitimate first moves and consults the search distances. This last step allows an initially empty face even in the covered-after-first experiment.

The covered-after-first search visits 97,600 graphs of size 21, 4,960 of size 22, 192 of size 23, and all eight terminals. Permitting empty intermediates raises the size-21 count to 101,632. Counts at the three larger edge sizes are identical.

Run python3 -B q4_global_direction_plateau.py and compare standard output with q4_global_direction_plateau.json. The program imports the face masks, complete initial catalog and whole-direction neighborhood generator from q4_empty_direction_moves.py. All counting and path tests use integers.
