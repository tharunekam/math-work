# Twelve- and thirteen-colour directed completions

For each ordinary tetrahedron-free triple family in the pinned rosters, the census maximizes the number of directed pairs that can coexist with this family. A directed pair from i to j permits the repeated triple (i,i,j). There are no monochromatic triples. Uniform weights yield (6E+3A)/n³, where E is the ordinary edge count and A is the number of directed pairs.

| n | E | Families | Exact directed maximum, with number of families |
|---|---|---:|---|
| 12 | 134 | 4881 | 46 (27), 47 (485), 48 (4321), 49 (48) |
| 12 | 135 | 89 | 47 (4), 48 (85) |
| 12 | 136 | 4 | 48 (4) |
| 13 | 173 | 13577 | 54 (34), 55 (651), 56 (11431), 57 (1461) |
| 13 | 174 | 138 | 56 (138) |

All 138 supplied thirteen-colour, 174-edge representatives realize 1212/2197. The 173-edge representatives reach at most 1209/2197. On twelve colours, no 134-edge representative has 50 directed pairs. Completeness of the ordinary rosters and the global twelve-deletion argument for 172 ordinary edges have independent certificates.

## Replay

With Node.js and the contents of this tree as the working directory, run `node outgoing-csp.cjs . exact --exact-all`. Use `node audit.cjs` to validate all stored lower witnesses by checking the four face triples on every colour multiset of size four. That audit also compares the optimizer with exhaustive enumeration of every partial orientation on all tetrahedron-free ordinary families through five colours. The original results in receipt.json were calculated under V8. The standalone Node programs share the exact function bodies.

Each gzip-compressed TSV in results records the zero-based input row, ordinary mask in decimal colex order, optimum number of directed pairs, a comma-delimited outgoing-neighbourhood mask per vertex, and the search node count. Input words use lexicographic combinations and the least significant bit of an outgoing mask represents vertex 0. To compare a replayed table, use e.g. `gzip -dc results/n13-e173.tsv.gz | cmp - exact/n13-e173.tsv`.

## Search argument

At vertex i, the destinations of outgoing pairs must be an independent set in the ordinary link graph. An unordered pair can receive at most one direction. The algorithm lists the maximal independent sets of each link as cliques in its complement. For a restricted row it intersects these sets with the current allowable destinations and discards proper subsets.

An optimal completion can always choose an inclusion-maximal independent set in the next row. Extend its tentative outgoing neighbourhood inside the remaining row domain. An added outgoing arc can displace at most one opposite arc from a future row. If its destination was already processed, an opposite arc would have removed this destination from the domain. Deleting a future arc preserves independence and never lowers total cardinality after the extension.

The recurrence tries these projected maximal choices and records the best feasible complete assignment. The sum of the separately optimized remaining row sizes is an upper bound. Whenever both rows require the opposite orientations of their common pair to attain their individual maxima, their combined total must lose at least one. Only vertex-disjoint such conflicts are subtracted. A row with no choice large enough to exceed the incumbent can be pruned.

The alternate audit enumerates all partial orientations by giving each unordered pair three choices. For a fixed orientation it computes the ordinary triples compatible with its directed forks and records the arc count for every subset. This audit shares no branch-and-bound argument.
