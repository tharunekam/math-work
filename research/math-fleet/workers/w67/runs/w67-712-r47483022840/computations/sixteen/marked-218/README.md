# Seven independent destinations at 218 ordinary triples on fourteen vertices

Assume 218 ordinary triples and a set O of seven vertices independent in the link of centre c. Let R be the six vertices outside O and c. Deleting inside O retains six independent destinations and therefore leaves at most 173 edges. Deleting inside R retains seven and leaves at most 171 by the thirteen-point marked bound. Any one-point deletion leaves at most 174.

## High thirteen-point deletions

If the centre deletion has q=173 or 174 triples, its original seven destinations have degree at least 39 in that deletion. Indeed each has degree at least 45 in the full graph, and its new ordinary pairs at c can meet only the six vertices in R. The centre can use only 57 old pairs. For each marked choice, the verifier first seeks  q−160 pair-disjoint old triples using available pairs. Such a packing rules out all possible ordinary links. If this certificate fails, enumerate the entire graph S of possible ordinary link pairs within R. Ordinary triples contained in R forbid triangles in S. For each a in O, the neighbours of a among R in the new ordinary link form an independent set of S intersected with the old ordinary link of a. A minimum vertex cover on these six vertices determines the least necessary number of omitted a–R pairs. The search tests its total with the number of absent edges of S against 57−(218−q). This excludes all 23,534,940 marked choices, including 6,308 choices requiring the exact six-vertex optimization.

If a deletion inside O has 173 ordinary edges, its seven-set becomes an independent six-set. All eligible old flags arise in 340 unconditional E173 types, with 353 distinct six-set flags. Adding the deleted marked neighbour forbids all six new pairs from the centre to the old marked set. The ordinary degrees in the final family are at least 45 for the old marked neighbours, 47 on R and 44 at c. All 2,401,788 nodes of the resulting full-row search fail. E174 types have no link-independent six-set. High deletions inside R were already excluded by the thirteen-point marked bound. Thus all thirteen-subsets have at most 172 edges.

## The maximum deletion at 172

The fourteen one-point deletions have a total of 11·218=2398 edges. All six deleting a vertex in R are at most 171. Since the centre deletion and the seven deletions in O are now at most 172, at least three inside O must attain 172. Fix such an o, so G=H−o has 172 edges and six marked destinations. In H, centre c has ordinary degree at least 46 and its codegree with o is at most six. Therefore c has degree at least 40 in G, so its deletion leaves at most 132 edges.

A maximum twelve-point deletion of G has at least 133 edges by averaging. It cannot delete c. If the removed vertex is a marked neighbour, the old twelve-point family has a marked independent five-set and at most 135 edges. Its centre must have degree at least 34 because the restored neighbour gains at most six pairs at c. If the removed vertex is an outsider, the old family has an independent six-set and hence at most 133 edges. These are the only possibilities. Restoring the old vertex and then o retains the marked centre and its destination labels throughout both lifts.

The row search enforces exact link size, forbids ordinary triangles in the new link, and applies the necessary degree and codegree inequalities from one- and two-point deletions. For G, deletion of its centre leaves at most 132. A marked-neighbour deletion leaves at most 135 and an outsider deletion at most 133. Two deletions avoiding the centre leave at most 102, 101 or 99 edges on eleven vertices according to whether two, one or zero of the old destinations were removed. In H, the single-deletion caps are 172, 172 and 171 for centre, marked neighbour and outsider. Two noncentral deletions yield caps 135, 133 and 131 according to whether two, one or zero marked destinations were removed. The last value follows from the exact rational marked certificate at F(12,7). The independent binary checker branches on a single link pair at once and checks the same necessary inequalities. It validates the old marker at every step. In both searches zero final children suffice without imposing any additional orientation assumptions at the terminal layer.

## Reproduce

```sh
python verify.py /path/to/zip10-11-12 /path/to/ordinary13.txt.gz > replay.json
cmp replay.json receipt.json
```

The three small archives are the previously checked unconditional sources at orders six to twelve. The complete higher thirteen-point ordinary roster is W67 blob 037333a6630b89dc43b2823c3df5791317412ed9. By default the verifier regenerates the E73 order-ten, E100 order-eleven and unfiltered E133 order-twelve layers. The E133 layer has SHA-256 3090ea3683233b7713b5652300ab4f00b22bce792dc8e275df1682b082760f6e. The optional `--e133` argument accepts that exact uncompressed content or a gzip copy. The whole-row and binary searches are run independently by default, and the verifier compares their complete labelled intermediate multisets before checking the empty terminal layer.

The two independent binary runs, with and without the optional disjoint-triangle pruning, both yield the identical multiset of 1,186 intermediate flags, with sorted SHA-256 f88d73bd924c921ed223e9b6266a9bebf4eedd85453bbe67517920f0e1f90122. The included pruned binary made 44,508,588 and 1,507,986 decisions at the two stages; the unpruned version made 84,076,898 and 2,510,112. Each terminal search found zero children.
