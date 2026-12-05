# Distance from a completion preserving the nine marked blocks

For either 138-row table in this directory, every complete 143-row direction design retaining its nine marked disjoint blocks would have to discard **at least ten** of the displayed 138 rows. With nine deletions allowed, the exact necessary-cover search exhausted 21,682 states for catalogue source 2 and 20,684 for source 3 and found no cover of the original 75 missed pairs. This establishes a lower bound and leaves feasibility at ten or more deletions open.

For a completion deleting at most k old rows, at most k+5 new rows can be inserted. Every new row containing an originally missed pair must avoid each pair belonging to a protected block. For its other pairs, any old row owning that pair must be deleted. The verifier enumerates every six-set satisfying these necessary conditions that contains at least one original gap. It records that row's directions, original gaps and conflicting old-row indices. The search chooses an uncovered gap and tests every available row through it, forbids any repeated direction pair among chosen rows, and maintains the bound k on the union of conflicting old rows. Rows covering only pairs freed by a deletion can be ignored because the test already fails to cover the 75 original gaps. The search yields 1,285,394 and 1,244,488 row candidates for the two inputs at k=9.

Reproduce from this directory with a C++20 compiler and Node.

```sh
c++ -std=c++20 -O2 -o /tmp/w247-nine-distance distance.cpp
node prepare-distance.mjs 2 | /tmp/w247-nine-distance 9
node prepare-distance.mjs 3 | /tmp/w247-nine-distance 9
```
