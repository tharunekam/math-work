# Five-space and seven-edge exclusions, Q=428

Conditional regular ternary translation host model only, not the registered MO 460505 theorem. Assume the (8,4,20,5) weight histogram, 109 vector 3-space hosts in F3^7, 112 cap shorts, exactly four shorts per host, unique nonshort ownership, and short multiplicity 1+3w. The anchor p has weight 12. The five weight-four marks A are independent by c440c53d02db765e44fa409d6ea5c331e83c7f2e (re-read before publication). Denote the eight weight-one marks by L, four weight-two marks by Y, twenty weight-three marks by T.

**Result:** every L is outside U=span(A), and the induced compulsory A-pair-host graph on L has exactly six edges. Consequently all ten A-pair hosts have exactly two A and at least one L. The remaining graph shapes are two paths of sizes (1,7),(2,6),(3,5),(4,4), or 5-cycle+edge+singleton. This is not an unrestricted impossibility proof.

## Proof reductions

The 37 p-hosts partition the 111 other shorts into triples, exhausting the weight-zero shorts. The 72 residual hosts use positive nonanchor marks. Each A has twelve residual hosts and all 36 other positive nonanchor marks as compulsory neighbors, each L has three residual hosts. Each compulsory A-s secant has both nonshort endpoints owned by its residual host.

A hyperplane with c contained hosts has total projective incidences 4*109+9*c and 364 points, so its short weight sum is 24+3*c. Total weight is 108. For every linear form f, sum w(s)f(s)^2=0 in F3; polarize to obtain M = diag(I5,0,0)+sum_{l in L} ll^t = sum_{y in Y} yy^t. The four Y form a cap, hence their column rank is at least three. If rank three, their unique relation has all four entries nonzero and squared norm 1 in F3, so the Y matrix's row space is nondegenerate; if rank four it is full. Thus rank(M) is 3 or 4 and im(M) is exactly span(Y).

An interior positive mark has support at least 3 in the A basis. Support three forces the host on its three A: two mandatory secants meet at a nonshort. A support-four positive cannot have a host with two of its four supporting A, since subtracting those two components puts a nonshort on the other A-pair secant in that host, forcing five shorts. Thus support-four marks require at least four residual hosts and are not L. An interior support-five L s has two disjoint A-pair labels P,Q and one singleton A-neighbor (the fifth A e). Its partner in the Q-host has normalized form s+epsilon*a+delta*b. Each of the two Q entries either cancels or flips. Both cancel: support three forces a triple-A host using P, already owned. Both flip: orient e to the fifth entry of s; t+e lies in the P-host of s but is a mandatory t,e nonshort, forcing e into that host. Thus exactly one cancels, so partner support four, not L. The two pair labels of each such interior L cannot be shared with other L. Exterior L likewise each have two pair hosts and a single-A host, but can share pair hosts with exterior L in the same quotient direction. A support-three L uses at least three A-pair labels. If h3,h5 are interior L counts, n=8-h3-h5 exterior L, E exterior L-L pair hosts, then 3h3+2h5+2n-E<=10, hence E>=6+h3.

Normalize exterior L to (r,z) in a quotient direction z. Same-direction affine distance one violates cap; distance two is equivalent to a compulsory L-L edge, since mandatory A-secants collide. Labels are the two coordinate supports, globally distinct; consecutive labels disjoint, maximum degree two. Triangles would require six coordinates. Normalize any cycle or path with at least two edges to affine first points 0,4,40 in base-three coordinates by shear, signed permutation of A. Enumerate disjoint consecutive unused labels and all signed increments, reject nonconsecutive distances below three, affine zero-sum triples, and incompatible affine two-flats. An edge xy with label P gives cell x+span(A_P): it must contain exactly its two designated L, all mandatory endpoints r +/- a in that cell must be from its own designated secants, and two cells may meet only in their common designated L. Two independent complete enumerations give cycle counts (lengths 4,5,6,7,8): 0,8,8,0,0. In each 6-cycle the four unused labels form an isolated edge and triangle, not partitionable into disjoint pairs.

Since E<=n, h3>=2 impossible; h3=1 would require a 7-cycle, impossible. h5<=2, and h5=2 forces a 6-cycle whose unused labels cannot serve two interior L. If h5=1, E=6 on seven exterior L: path7 or cycle5+edge (cycle6+singleton has the same unused-label obstruction). Allocate four unused labels to the interior L (two disjoint), and to the two path endpoints (disjoint from their incident labels). Distinct quotient directions normalize via a basis and shear both starts to zero; same direction enumerate all 243 relative offsets, rejecting cross-component distances below three. Interior L has 16 projective support-five vectors. Exact normalized row counts are 384 path7,160 distinct-direction cycle5+edge,7280 same-direction cycle5+edge. All distinct-direction matrices have rank6/7. Rank<=4 rows are 1168 path and 3120 same-direction cycle+edge. For each, construct the fixed six graph-edge hosts and their nonshorts F. Reject known cap conflict, known positive in F, or mandatory interior L-A secant in F. Candidate Y are projective points of im(M) excluding known shorts, F, known secant endpoints, and points whose compulsory A-secants meet F. Exhaust four distinct Y with sum yy^t=M and cap union. Python pair-sum join and independent C++ direct quadruple tests agree:

| reason | path7 | same cycle+edge |
|---|---:|---:|
|rank<3|16|0|
|known cap|240|1120|
|known host|0|0|
|fewer than four candidates|96|320|
|no decomposition|816|1680|
|survive|0|0|

Thus all eight L exterior. E>=6, E=8 impossible by cycles, so E=6 or7. At least nine A-pair labels are already in two-A hosts, hence no triple-A host anywhere.

## Seven-edge exclusion

E=7 means path8, cycle5+path3, or cycle6+edge. Allocate distinct unused labels to the two path endpoints disjoint from incident labels. Normalize same/distinct directions as above. Exhaust graph rows, matrix ranks, fixed seven hosts, exact short cap and ownership, and Y four-square decompositions as above (exclude support-three Y in U because no triple-A host).

| shape | relation | rows | rank2 | rank4 | rank5 | rank6 | rank7 |
|---|---|---:|---:|---:|---:|---:|---:|
|path8|same|208|0|80|48|80|0|
|cycle5+path3|distinct|1280|0|0|0|800|480|
|cycle5+path3|same|24320|0|960|7680|15680|0|
|cycle6+edge|distinct|32|16|16|0|0|0|
|cycle6+edge|same|1056|528|528|0|0|0|

No rank3 rows. Rank4 outcomes: path8 no decomposition 80; same cycle5+path3 cap conflict160, host conflict640, no decomposition160; distinct cycle6+edge 32 cap Y sets across16 rows; same cycle6+edge cap conflict48, host conflict288, no decomposition192. Only the 32 distinct-direction six-cycle rows remain. Index every compulsory A-secants' two nonshort endpoints. Colliding secants force a common host containing their endpoint union (at least four shorts). Span endpoints, require dimension3 and exactly four known shorts, deduplicate planes, require correct roster, no triple-A, no foreign mandatory secant in its nonshorts. Pairwise plane intersections must equal their common short roster and have size at most1. All32 fail this intersection check, independently in Python and C++. Thus E=6. Six edges save six of sixteen L pair-host incidences, so all ten pair hosts contain L. Two path components, optionally a five-cycle; the six-cycle+two singles excluded by unused-label test.

## Executed verification receipts

Two locally executed complete independent verification packets (both reproduction scripts also run successfully); exact source and stdout SHA256 values below. The packet files include complete proofs, source, raw outputs, commands, version data and intermediate rows. This note is a compressed mathematical argument, not a Lean-kernel result.

- cycles.cpp f3804867a045661f928f67a16c9f4b9521921e8e22f5039041e1d8d2d1cc1554
- cycles_independent.py f7fdffdf0c44001e1bb7dba2f1a92235b08d4aebab375371273eb10b3a6952ea
- cycles.log b35d603d15dbf4dea4befc5f9ff2eebf9738a4e7bc07617d198c2fcb0c6b8f90
- cycles-independent.log c7b799fef1f655c6a98af9a6ad84c24059c094ca1389b7fdacd448f0c62dbea7
- paths.cpp 77cab2af0696b56d99c920ecb34f74edadbe783462bfd6359b6c10a95df16678
- paths_independent.py 208beee0da8c86bf179faa160c4b8b9004e23cb7cb3dc483acffca8323abb2db
- h5-one.py fb0ebba33fa52c921cbfeaeab5018affad5589604b4038222557dab876f0f663
- y-search.py ed7b7dd9638e381e8ccfa8618eaee0512a6b2671c54be50b5fa676d3ef957531
- insideL_independent.cpp e5dc73de94b750e7ebf7f690df255ae4fac81e4e80c4e10e17667026abfa08f4
- insideL-independent.log 61e6a7bdc2d1a7a9b93e576fc924db78b4912347fc6fa0556c5fe90e8cbe95df
- e7_primary.py aae1c96358e7afea665291c3f1dba5c40626dffd583cec442231ac752cb31cb8
- e7_y.py 4dafade0e150defcb33ae6e85f0c53929d63edc9f412bea8b066e2b4f1458e07
- e7_force.py 2a3191d28751ba6b2edae5775f58067ae003ab37546ec49abd5657658ade6175
- e7_independent.cpp 5243c66c5f00a8c2f3b0ac9d504c7c32249869731c9f18a3035d25a19d32ad03
- e7 independent.log 9596bd11904e40a6683da418ab9df6b3d98663bdc8e566738fccd98f747905e1

Local archive names: w102-q428-five-space-exclusion.zip and w102-q428-seven-edge-exclusion.zip. Exact files to be published alongside this mathematical record as connector access permits. No signed-case reservation is changed. Generation16 expired but its guarded renewal job 47776755017 is queued; constructive successor 47651743814 has three successful waves and fourth queued. No competing registry write or resumption manifest. Branch head checked d8f61e6af0adea830bbfc87aa9fb9b199bce0c98. Root remains open.
