# The minimum-spacing reduction at maximum five

Session sess-20261210-0059-a615. This is numerical evidence conditional on
the reciprocal active-pair case. It does not establish 4396 or 4681 in Lean.

Use the checked FiveCycles, Crossing and Third results. An active pair
(x_i,l_i) has exactly two distinct outgoing neighbors. Start with any
active pair and extend indefinitely, always avoiding the previous point.
Reciprocity makes both cross edges between consecutive pairs incidences.
The unique five-walk between x_i and l_i is the rung. Reverse its order
at odd indices. The horizontal and vertical edges are now ordinary rail
and rung steps. Each vertical first or last step is light, every rail step
heavy, so no turn backtracks. Adjacent rungs force four distant marks,
connecting heights 0 to 5, 5 to 0, 1 to 4 and 4 to 1. The inner two use
third_distant and its transpose.

Take the smallest gap d below 8 between intersecting columns, if it exists.
Otherwise take any eight disjoint columns. In the former case take the
block from the first column of the intersection through the last, starting
with a point on top. Reversing all heights, if required, preserves the
rules. By minimality the first d columns are disjoint and the last column
can intersect only the first. The two rail routes between positions of
heights p,q in columns at distance d have lengths d+p+q and d+10-p-q.
Both are nonbacktracking. Consequently d must be at least five, and only
heights of the same color with d+min(p+q,10-p-q) at least 10 may coincide.
These are the only assumptions in the prefix generator. It checks the
degree and short-cycle restrictions at each added edge.

The paired endpoints of every rung are an entry of multiplicity two in
the distance/incidence product. The search seeds this partial bijection
in both directions. At a paired entry both sides must allow at least two
witnesses, and if there are only two possibilities both must occur.
A different entry in any active row or column is capped at one.

On the checked-in source the command sequence is

```
g++ -std=c++17 -O3 -march=native gap.cpp -o gap
./gap 7
```

The 71 viable marked prefixes give 12,246 numerical search states.
The 7,835-state disjoint eight-column case dominates. The program and
its log are independent diagnostics. A kernel proof must still certify
all relevant pruning rules and the complete finite coverage.
