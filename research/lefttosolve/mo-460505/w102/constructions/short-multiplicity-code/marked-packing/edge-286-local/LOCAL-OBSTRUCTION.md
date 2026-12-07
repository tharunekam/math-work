# The five saturated marks at nonpivot squared weight 286

In the regular ternary 2,187-point problem, the putative nonpivot multiplicity counts (9,2,21,5) at weights 1,2,3,4 cannot occur with a pivot of weight 12. The complete local census below uses no permutation symmetry assumption on a design. Labels can be relabeled when enumerating possible incidence configurations.

## Marked vector host planes

A short ray of weight w belongs to 1+3w selected vector hosts. Distinct hosts meet in at most one ray and every nonshort ray belongs to exactly one host. Each host plane has exactly four short rays. All 112 short rays form a projective cap in PG(6,3).

The pivot's 37 hosts contain the other 111 shorts exactly once each. Every nonpivot mark of weight w therefore has 3w remaining host incidences. For the specified 37 nonpivot marks these incidences total 288, filling every one of the four short positions in all 72 remaining hosts. Call these four-mark subsets blocks. A weight-four mark occupies twelve blocks, so it pairs in those blocks with all 36 other marks exactly once.

Write H for the five weight-four marks and L for the nine weight-one marks. A light mark has only three blocks in which to see the five maxima. It needs at least two additional maxima beyond the first maximum in each occupied block. A block containing k maxima can supply at most (4-k)(k-1) such additional incidences, counted across all its nonmaximal points. This is two when k is two or three and zero when k is one or four. If even one block contains three maxima, the ten pairs in H use at most eight blocks containing multiple maxima, so the supply is at most sixteen. A four-maximum block also gives too little. The nine light points need at least eighteen. Consequently each pair in H occurs in its own two-maximum block. The numbers of blocks with two, one and zero maxima are respectively 10, 40 and 22.

Each light point lies in two of the ten two-maximum blocks and in one single-maximum block. The labels of its two blocks are disjoint edges of the complete graph on H. Two different light points cannot determine the same pair of blocks. Otherwise those blocks would share two rays.

## Four Petersen-graph types

The nine light points therefore determine nine distinct edges of the Petersen graph KG(5,2). Vertices are the ten unordered pairs of maxima. Two vertices are adjacent if those pairs are disjoint. Every vertex has degree at most two because its block has only two nonmaximal positions. Among the 5,005 nine-edge subsets, precisely 215 meet this degree restriction. Relabeling the five maxima gives four orbits.

| Components, with path sizes counting vertices | Labeled copies | Options for the two remaining nonmaximal positions |
|---|---:|---|
| Nine-cycle plus isolated vertex | 20 | Two distinct marks |
| Ten-vertex path | 120 | Two distinct marks |
| Eight-cycle plus two-vertex path | 15 | Two distinct marks |
| Five-cycle plus five-vertex path | 60 | Two distinct marks or one common mark |

A common remaining occupant requires two different block endpoints whose maximum pairs are disjoint. The two blocks must also have no preexisting common light point. Only the last type satisfies both tests. Label the maxima 0 through 4 and the light points 5 through 13. The spare occupants have labels 14 and, when distinct, 15.

## Exhaustive signed ternary realization

If four distinct cap points lie on a projective plane, their four representative vectors satisfy one linear relation with all four coefficients nonzero. For every fixed set of ten four-mark blocks, enumerate a sign at each incidence of its ten relations. Multiplying a relation by minus one and independently changing the sign of a ray representative both preserve the geometry. Fixing signs on a spanning tree of the connected bipartite incidence graph exhausts these choices up to sign changes. The remaining signs give 32,768 choices for each sixteen-mark type and 65,536 for the fifteen-mark type. No independence of the five maxima is assumed.

For each sign choice, factor the free vector space on the marks by the ten relations. Every actual realization is the image of this universal vector configuration under a linear map. Discard zero or repeated projective marks and collinear triples. In each two-maximum block check the full ternary projective plane. Its nine nonshort rays cannot occur in another such plane. The second implementation reconstructs the same nine rays as the union of the non-short points on the six secants of the quadrangle.

Every line from a maximum to another mark lies in a selected host. If that pair occurs outside the ten specified blocks, its two other line points must avoid the ten planes' nonshort sets. Those two nonshort points also cannot be occupied by a pair line through a different maximum outside the ten blocks. Indeed the joint host would then contain both maxima, and their unique common host is one of the ten specified planes.

These rejections survive further linear images in every valid realization. A collapsed known ray or cap triple remains invalid. If a nonshort on a prescribed secant were mapped to zero, its two marked endpoints would become proportional. If two incompatible host incidences share a nonshort before the linear map, their images would force two distinct hosts through the same nonshort. The labels retain their prescribed exclusivity in any realization.

| Petersen type | Spare occupants | Sign choices in the incidence-tree normalization | Passing universal configurations | Passing rank-six quotients |
|---|---|---:|---:|---:|
| Nine-cycle plus isolated | Distinct | 32,768 | 0 | 0 |
| Ten-vertex path | Distinct | 32,768 | 0 | 0 |
| Eight-cycle plus two-vertex path | Distinct | 32,768 | 0 | 0 |
| Five-cycle plus five-vertex path | Distinct | 32,768 | 112 | 0 |
| Five-cycle plus five-vertex path | Common | 65,536 | 16 | 2 |

The 128 passing universal configurations all have rank seven. Each was projected through every one of the 1,093 candidate kernel directions and checked again. A separate program normalizes signs by traversing the graph on nonmaximal marks and reduces closing relations one at a time. Its normalization retains two sign-equivalent copies of each passing configuration. It finds 224 and 32 at rank seven, and four rank-six images exclusively in the common-spare case. Independent physical-coordinate Python replay confirms all four rank-six configurations satisfy the local tests and none of their 364 further projective quotients does.

## Signed covariance and the rank bound

The established ternary self-orthogonality of the weighted short-ray columns gives the sum of the tensors of the five maxima and nine lights as the sum of the tensors of the two weight-two marks. A tensor here is the outer product of a representative column by itself, unchanged on negating the representative. These are all contributions modulo three. The pivot has weight twelve and the weight-three marks contribute zero.

In the surviving Petersen type, quotient by the span of the five maxima. The four-term block relation makes the projected light columns equal up to sign within each connected component. Thus the five lights on the cycle and four on the path contribute respectively 2 and 1 times the tensor of a single projected representative on each component. If the two representatives were independent, their tensor sum would have determinant 2 on its two-dimensional column space, up to a nonzero square. A tensor sum of two columns with rank two has square determinant on that space. This is impossible over the ternary field. Hence all fourteen maxima and lights span rank at most six. Each spare point in the surviving pattern is a combination of two maxima and an existing light in its own endpoint block, so the same bound covers the entire local configuration.

On both surviving rank-six images the actual fourteen-column signed covariance has rank six. It cannot equal the tensor sum of two weight-two marks, whose rank is at most two. The independent Python quotient check also closes all lower ranks directly. Equivalently, any further one-dimensional projection drops the tensor rank by at most two. A rank-five realization would still have tensor rank at least four. In rank at most four, a ternary cap has at most ten points. Through one point of a cap in PG(3,3), count the other cap points in the thirteen planes on that point. Each such plane has at most three further cap points and each further point lies on four of them.

This excludes the entire specified nonpivot histogram. Together with the separate proof that this histogram is the only nonpivot squared-weight-286 case, and the earlier upper bound 286, parity gives a nonpivot square-sum upper bound of 284 in the weight-twelve-pivot setting.

## Replay

Run in an isolated copy of this directory. Python uses the standard library. Both C++ executables use C++17.

```sh
python3 petersen-layer.py
python3 build-edge286-inputs.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror independent-286.cpp -o independent286
./independent286 unlabeled-286-blocks.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror quotient-286.cpp -o quotient286
./quotient286 native-286-templates.txt > all-quotient-286.log
python3 check-four-286.py
```

The complete incidence-tree census is in `second-286.log`. The four original-coordinate images, their pivot tests and the lower-rank audit are in `four-rank6-pivot-286.json`. The separate square-sum-288 recheck and the projective cap extension bounds do not enter these calculations.
