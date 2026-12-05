# Nine-point four-dimensional originals through 26 top faces

For a four-dimensional original on nine vertices, every residual off-apex chart with at most eleven old top faces extends. Thus all such originals with f≤26 extend, since the minimum number of off-apex faces is at most floor(4f/9). The independent all-dimension dense bound gives the conclusion at f≥48.

The residual top cells are five-vertex sets on the other eight points. In their actual signed four-set row incidence write b for singly occurring rows, S for total excess over two on the shared rows, c for capped shared rows, and t for retained nonzero rows after exhausting free off-apex moves. Then

`2t=5h−b−S−2c.`

A W01 active-rank failure requires t−h≥10, so the effective number b+c of removed occupied rows is at most 3h−20. All other caps are irrelevant. An acyclic input has full binary column rank on the remaining rows. W01 applies directly through h=9 by corank. A disconnected residual at h=10 or 11 splits into ridge blocks of sizes at most 9: every block has at least three vertices in its column-intersection graph, since two distinct top simplices share at most one ridge and all singly occurring rows have been capped. Thus it suffices to check connected 10- and 11-cell blocks.

| h | Effective cap limit | Search states | Presentations | Isotypes | Surviving rank filter | Binary-deficient row choices | Actual first-basis unit |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 10 | 2,187,843 | 2,511 | 6 | 1 | 2 | 20 |
| 11 | 13 | 44,501,654 | 112,727 | 125 | 36 | 62 | 856 |

Every nonexcluded matrix in either exhaustive row test has a genuine unit maximal minor. Reinstating the singleton pivots and applying the original W01 apex theorem gives the required extension. The sources at `9abfbdbf1aee055b61f99dcccd5a1740c562bf43` include the extended checker and preserve the previous dimension-three replay commands. Compile `apex_residue.cpp` and `canonicalize.cpp` with C++17 and optimization. For each row of the table execute

```sh
set -o pipefail
./apex_residue --five-vertex-cells "$h" "$b" | ./canonicalize "$h" > types.txt
python3 rank_filtered_minors.py types.txt "$h" 5
```

The row tests use the registered alternating simplex incidences, exact binary elimination and integer fraction-free determinants. Higher residual counts require further arguments or finite computations. 
