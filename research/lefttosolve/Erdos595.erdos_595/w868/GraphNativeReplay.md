# Graph-native finite refutations for Erdős 595 research

The archive contains 20 clausal refutations. Sixteen concern normalized 11- and 12-vertex candidate profiles, three concern partially specified ten-vertex templates, and the last gives a second proof for the smallest 11-vertex profile. These results concern the finite nonfolding threshold within the Erdős 595 investigation. The infinite conjecture remains open.

Each archive directory supplies its exact DIMACS input, an LRAT proof using only reverse unit propagation, and a witness for each source clause. The manifest records the digests before and after trimming. The 11- and 12-vertex cases start with four independent classes away from a minimum-degree center. The marked representatives are exactly its neighbors. The ten-vertex cases require only one specified center neighbor per class. Every other center edge is free in those three cases.

A degree row rules out too few neighbors. A clique row forbids a specified four-clique. A coloring row requires a monochromatic edge under a specified four-coloring. The independence rows use the fact that an independent set meeting at least 20 distinct edges leaves at most eight edges in its complement, which makes the complement three-colorable when the graph is four-clique-free. Budget rows count edges in the complement of an independent class, separately from the edges meeting that class. The hardest 12-vertex profile also uses the lexicographic order of adjacency rows among vertices in the same prescribed class and center-neighbor group. A lexicographically maximal labeling realizes all those comparisons simultaneously.

Compile the bundled MIT-licensed LRAT checker and run the Python witness decoder and independent checker from this directory.

```sh
cc -O2 lrat-check.c -o lrat-check
python replay_direct_archive.py graph-native-core.tar.gz graph-native-core.json --checker ./lrat-check
```

The archive stores 32,214 source clauses and 97,850 derived clauses after dependency trimming. The replay uses Python 3 and a C compiler. `receipts/graph-native-archive-replay.stdout` records the successful run against every archive member. A successful LRAT check certifies the encoded Boolean contradiction. Only the cases with matching separate Lean receipts have also been checked inside Lean's kernel.
