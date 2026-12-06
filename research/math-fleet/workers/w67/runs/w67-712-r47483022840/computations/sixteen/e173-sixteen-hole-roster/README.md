# All orientations of the thirteen-colour, 173-edge ordinary skeletons with at most sixteen holes

The input file ordinary13-h16.txt has 1,461 rows. The row index is zero-based. The ordinary triples are in lexicographic order. For each input row, the output gives the row index followed by thirteen decimal bitmasks of destinations. Every accepted row assignment has exactly 57 arcs and 15 exceptional triples. The 10,266 assignments are all distinct within their input skeleton and the two searches agree entry by entry after sorting. The largest output for a single input has 101 assignments.

A fork is an ordinary missing triple with one vertex directing to both others. Two directions between the same pair are incompatible and an ordinary triple cannot carry a fork. Each vertex's destination set is an independent set in its ordinary link. Forks from different sources are disjoint, so the bound of at most sixteen exceptional triples is exactly the threshold of 97 for the sum of binomial(outdegree,2).

The first search chooses a largest legal destination set for every vertex conditional on currently included and excluded arcs. Their fork totals bound the score of every continuation. If the upper-bound assignment contains opposite arcs, the first direction is either absent or present. Requiring it simultaneously excludes its reverse and all incompatible destinations from that row. If the upper-bound assignment is valid, the search records it and partitions the remaining assignments by their first differing unfixed arc. Both partitions are exhaustive and disjoint.

The second search fixes a complete independent destination set at one vertex per step. It prunes a partial assignment by requiring sufficient total forks and, independently, by a yes/no conflict test on row maxima. That test can reject a state only if excluding each direction of an opposing pair has no solution. An opposing-pair-free system of maximum rows realizes its upper bound.

Reproduction requires a C++20 compiler and Python 3. The two row lists and counts have different orders and traversal sizes. Their hashes are the values produced by the commands below with the supplied sources.

```sh
g++ -O3 -std=c++20 enumerate_conflicts.cpp -o conflict
g++ -O3 -std=c++20 enumerate_by_rows.cpp -o by-rows
./conflict 97 conflict-rows.tsv < ordinary13-h16.txt > conflict-counts.tsv
./by-rows 13 97 second-rows.tsv < ordinary13-h16.txt > second-counts.tsv
python check_roster.py ordinary13-h16.txt . > replay.json
cmp receipt.json replay.json
```

The Python verifier independently checks the ordinary tetrahedron condition, every ordinary triple, every direction, the threshold, the absence of duplicates, and the equality of the two complete outputs.
