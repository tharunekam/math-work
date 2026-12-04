# Every global minimum-energy maximizer in Q6 has no empty face

Every 132-edge square-free subgraph of Q6 with degrees four or five
has no empty coordinate face. It follows that all global maximum-edge,
minimum-energy graphs in Q6 have exactly four opposite-pair faces and
have `D_i<=0` in each coordinate. The restriction on the global edge
count and degree energy is essential to the following finite proof.

The extremal value `ex(Q6,C4)=132` is due to Harborth and Nienborg and
is recorded in Table 1 of Zhou, Ma, Yang, Ren, Yang and Li, *The
Extremal Number ex(Q7,C4) and Further Bounds for C4-Free Hypercube
Subgraphs*, arXiv:2611.27284v2.
https://arxiv.org/html/2611.27284v2

The degree sum at 132 edges is 264. Summing `(d-4)(d-5)>=0` gives
`E>=9*264-20*64=1096`, with equality exactly for degrees four and five.
The verified Minamoto graph in `reference-q6-132.jsonl` attains that
value, as documented in `minimum-energy-odd-face-incompatibility.md`.
Thus every global minimum-energy edge maximizer satisfies the degree
hypothesis used here.

## Four rooted Q4 fibers

Assume an empty face, and write `Q6=Q2 x Q4` with that face at outer
address 0000. At each of its four vertices all four outward edges are
required, because the horizontal degree is zero and the total degree
is at least four. Hence each of the four Q4 fibers over base Q2 vertices
has a full star at 0000. Also, every vertex in every outer fiber has
outer degree at least two, since it has at most two horizontal edges.

The following rooted Q4 catalog is checked exhaustively by two
independent enumerations. Every square-free Q4 with a full root star
has at most 22 edges. With at least 21 edges and minimum degree two,
there are 5,784 labeled fibers of size 21 and 448 of size 22.

The fifteen nonroot horizontal Q2 layers have at most three edges
each. Reaching 132 therefore forces the total outer count to be at
least 87. Since no fiber exceeds 22, the only possibilities are

| Outer fiber sizes | Horizontal edges | Nonroot horizontal layers |
| --- | ---: | --- |
| 21,22,22,22 | 45 | All fifteen have three edges |
| 22,22,22,22 | 44 | Fourteen have three edges and one has two |

In the first case a base-square symmetry places the 21-edge fiber at
base vertex zero. Label the four base vertices 0,1,2,3, with opposite
pairs (0,3) and (1,2).

## A common nonroot edge is forced

Two opposite base fibers cannot both have outer degree two at the
same address y. Both corresponding base vertices would need their
two horizontal edges to reach total degree four. Opposite vertices
of Q2 together cover all four horizontal edges, contradicting
square-freeness. Thus the sets of degree-two vertices in opposite
fibers must be disjoint.

For each compatible ordered pair of opposite fibers (A,B), record
the mask

```
(edges(A) intersect edges(B)) minus edges incident to 0000.
```

The exact catalog gives the following counts.

| Sizes | Compatible ordered pairs | Distinct common nonroot masks |
| --- | ---: | ---: |
| 21,22 | 4,008 | 952 |
| 22,22 | 1,488 | 588 |

Every one of the 952 masks in the first row has nonempty intersection
with every one of the 588 in the second. Indeed, the minimum
intersection size is one. For two masks from the second row the
minimum intersection size is two. The checks cover 8,178,048 labeled
fiber quadruples before deduplication by common masks.

It follows that in either size case there exists an outer edge yz,
with neither endpoint 0000, present in all four outer fibers.

## The final mixed-face contradiction

The horizontal layers at y and z must have disjoint edge sets. Any
common horizontal edge would form a full square with the two retained
copies of yz at its endpoints. But their two edge counts sum to at
least five. This follows immediately from the table, since at most one
nonroot horizontal layer has fewer than three edges and that layer
has two. Two disjoint edge subsets of Q2 have total size at most four.
This contradiction excludes the empty face.

At 132 edges and energy 1096, the identity

\[
2D=E-2ne+2^n n(n-1)/4=1096-1584+480=-8
\]

gives `D=-4`. With no empty face, exactly four faces have two opposite
edges. In every direction i the only nonzero contributions to D_i
are therefore negative.

## Independent verification

The C++ verifier fixes the root star and enumerates three possibilities
for each of the six lower rank-two pairs, followed by all subsets of
the other sixteen edges. It tests every candidate face directly.

The Python verifier independently constructs all 2,902 square-free
Q3 facets, selects one of the 198 with a full three-edge bottom star,
and joins two facets over every vertical mask containing the root.
It checks mixed faces through the intersection criterion. This
reconstructs the complete rooted Q4 catalog by a different decomposition.
Both implementations then compute the diagonal compatibility, common
masks and minimum intersections directly. They agree on the counts
above and on the 64-bit checksum of all sorted eligible fiber masks.
Correctness of the intersection check uses explicit masks in each
implementation. The checksum only compares their reconstructed catalogs.

```
g++ -O3 -std=c++20 -Wall -Wextra -Werror w33-research/overlap/global-q6-verify-rooted-fibers.cpp -o w33-research/overlap/global-q6-verify-rooted-fibers
w33-research/overlap/global-q6-verify-rooted-fibers > w33-research/overlap/global-q6-rooted-fiber-receipt.json
python w33-research/overlap/global-q6-independent-facet-verifier.py > w33-research/overlap/global-q6-independent-facet-receipt.json
```

All commands completed with status zero. This is an ordinary proof
with two exact finite enumerations. The unrestricted asymptotic defect
estimate and a Lean certificate remain open.
