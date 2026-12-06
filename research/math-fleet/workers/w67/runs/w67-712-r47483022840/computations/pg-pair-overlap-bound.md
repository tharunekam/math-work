# Pair-incidence slack tightens the seven through nine defect budget

Use the same 13 normalized projective points and the 234 four-caps (four-sets containing no collinear triple). Each of the 78 pairs is contained in exactly 18 caps; each noncollinear old triple is contained in at most four caps (previous cap-incidence calculation).

For a set P of pairs, define its overlap slack as 18|P| minus the cardinality of the union of its cap masks. Adding a pair increases slack by the cardinality of the intersection of its cap mask with the previous union. This is nonnegative and makes the following exact search sound: enumerate increasing pair indices, reject an index if its current overlap exceeds the remaining slack, and reject a node if too few eligible later indices remain. These deletions remain valid for all extensions, because later unions only grow and the remaining slack only decreases. No projectivity or unproved classification is used.

The native ten-pair search at slack 10 exhausts 23,042,793 nodes and finds no solution. Therefore any ten pairs meet at most 169 of the 234 caps. The same bound holds for fewer than ten pairs by padding with arbitrary distinct unused pairs. The seven-pair test at slack 2 actually finds a witness; the deepest visited prefix of an excluded larger search must not be mistaken for the maximum feasible prefix length.

Let d be the number of missing PG triples, e the number of non-PG old triples, p the number of link pairs, and suppose total <=69. Then e+p<=17+d and 234<=4e+18p, so 14e<=72+18d. If 7<=d<=9 and e>=d+7, then p<=10 and e<=16. The refined pair union bound implies 234<=169+4e<=233, a contradiction. Thus e<=d+6 for d=7,8,9, improving the old-row screening budgets to 13,14,15 respectively. This is a conditional native reduction, not an exclusion of all seven-, eight-, or nine-defect coverings. The refined incidence bound has not yet been kernel-registered.

## Reproduction

The original executable source is w67_pg_pair_overlap.cpp (Git blob 66c1a2338565c4052dfb57fece9fdaa54cfebfb9; SHA256 f8acc1de8f97018fe2eae35ad812a99a681814d7d0dc1478c948501eef0907d0).
The exact additional executed source is obtained with:

```sh
sed 's/{{10,2}}/{{7,2},{10,3},{10,4},{10,5},{10,6}}/' w67_pg_pair_overlap.cpp > w67_pg_pair_overlap_extended.cpp
sed 's/{{10,2}}/{{10,7},{10,8},{10,9},{10,10}}/' w67_pg_pair_overlap.cpp > w67_pg_pair_overlap_more.cpp
g++ -O3 -std=c++17 w67_pg_pair_overlap_extended.cpp -o w67_pg_pair_overlap_extended
./w67_pg_pair_overlap_extended > w67_pg_pair_overlap_extended.stdout
g++ -O3 -std=c++17 w67_pg_pair_overlap_more.cpp -o w67_pg_pair_overlap_more
./w67_pg_pair_overlap_more > w67_pg_pair_overlap_more.stdout
```

Compiler g++ (Debian 14.2.0-19) 14.2.0. Each of the three completed programs compiled and exited zero. An earlier 11-pair slack-16 attempt timed out and is NOT evidence of impossibility. Source SHA256 extended b606b91b5b379db702debf80189909557bfb6e1568e19f3f67e81f93e9675012, more 9119a5d746b46db5c1076695ddb23d40f803245658a26d848b792c0a8f1ebdbe; Git blobs bf14a2af73d4f2d24743ae8eeb619f7c9ef2e802 and fc03c74b04f7dcd26732387035088f7e2a8e72d3. Exact stdout SHA256 original cda6967d783cf0761d2678e6b3cf57bc46bda71db971436eaddf46ef9af97249, extended 8af95832bc34549c5a5a90932de0389ef60fe8bb4b271cb1ca35ce45ecb70502, more cc4da753b8efaee25887c11e47f36eb54293858803475ae5f493952c25b60bf5. Raw stdout files are archived separately. No axiom audit is claimed for the native enumeration.
