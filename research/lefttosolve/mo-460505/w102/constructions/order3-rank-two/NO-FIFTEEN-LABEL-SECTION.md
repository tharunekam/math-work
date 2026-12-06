# No fifteen-label invariant section in the (3,3,1) model

Conditional on the regular ternary translation model (2187,3,27) and the linear order-three Jordan type (3,3,1), every invariant section has at most 14 exterior orbit labels.

The earlier NO-SIXTEEN-LABEL-SECTION.md bounds every section by 15. FIFTEEN-LABEL-FRONTIER.md classifies all size-15 sections into 1420 centralizer classes and excludes the 40 exceptional classes (18,6,16 by quadrangle) by exact full-cap enumeration. The pinned deletion manifests at 7d23a86f067be3a038e14f8a0241d40d96aad542, 79859edac4574529a0d01a45866e2347f6be5989 and 37495d7f66ca98991f6a819f5920c20983c26718 have exactly one deletion entry for each of the 1380 nonexceptional classes and none for any exceptional class. Their parent sizes are 276,276,138,276,276,138. Use the exact transformed masks in manifest order, not the original normalized tuple. For each parent the source enumerates the indicated inclusive one-based range.

For each representative the four fixed quadrangle points and 45 exterior points give a 49-point cap. Since the zero section cannot contain any additional labels, the remaining 21 labels must come from the 216 nonzero-height orbit candidates. Construct the exact physical projective pair graph and forbidden triples as in NO-SIXTEEN-LABEL-SECTION.md. A full cap must satisfy the chart bound 12, layer bound 6, all nine section bounds 15, and for parents 0,1,5 the integer hyperplane cuts from NO-SATURATED-SECTION.md. Each cut has size 168 and threshold 33; the inequality 24*168>108*33 forces a witness in the remaining candidate pool. Base coefficients are checked in every representative. Two exhaustive traversals of the common physical graph (mandatory witness partition and reversed greedy-color search) yield no size-21 leaves. No resource cutoff is applied.

| Parent and interval | Classes | Primary clique nodes | Secondary clique nodes | Immutable source commit |
|---|---:|---:|---:|---|
|0 1–69|69|348581|818350|eae6de39cbd10d92a9c4a2ca5088472481346ac2|
|0 70–138|69|372140|959795|649dbb414bb29939416f9bf3cc7b0700c97fd2ce|
|0 139–207|69|374500|922665|b59b832cfe3af3b9488666e9aeaa79b6292368f2|
|0 208–276|69|461493|1403036|adf8628f710c64dfecc42b03a26b6cf94b8a072c|
|1 1–138|138|147370|598515|39061483c0d25043b5abcfe1d41f33a68ad196a0|
|1 139–276|138|176101|771061|53a102863eb9a5d31cd3d4ff3ff817a58af9c334|
|2 all|138|22736|28230|b9fa9352138777b4d03aa93c8e52fa1a4ae162da|
|3 1–138|138|33516|84565|df7740ec2a32d7b5a71f30025e5711bd814eba42|
|3 139–276|138|33268|112667|501d3d9d394d160798c89c46aed28dfab1f12af3|
|4 1–138|138|37306|42505|2ff080f956855cd404693733edc71765f2e4b6ed|
|4 139–276|138|41663|49346|b8418bfb4a7b63c602218719b1ab1c2ac869be1a|
|5 all|138|82538|54455|825e643b33e25cb095c1facdacde08a15bedcb0a|
|Total|1380|2131212|5845190|zero leaves|

All four previously published interval sources (parents 2,3 and first half of 4) were reread, checked against the manifest ranges and replayed in this run. The eight new disjoint ranges were executed in an exact JavaScript runtime, committed individually and read back byte-for-byte. All new sources include assertions on replay totals. The two search orders share the physical compatibility construction and are not independent implementations of the entire geometry. Earlier exceptional-class evidence remains at 52e8ae39e02ba25a6e4546f1c6d61e36d53b712f. Combining the exhaustive partition with the previous upper bound proves the claimed conditional bound. No constructive interval is reassigned. The 14-and-smaller section models remain open, as does the registered root. No Lean verdict or upstream submission is claimed.
