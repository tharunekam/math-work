# All incidence automorphisms of bare specimen 323 are translations

The 36 signed Bose triple orbits of specimen 323 and its vertical triples give a partial Steiner triple system on F₃⁷. Its full automorphism group consists of the 2,187 translations. This includes arbitrary point permutations preserving the specified partial incidence. Consequently the point stabilizer is trivial, and the conditioned D(1297)=33 search has no nontrivial normalized symmetry that could exchange its vector-host alternatives.

There are 78,732 translates of the 36 long primitive triples and 729 vertical triples. Their 238,383 unordered pairs are distinct. Each point lies on 109 triples. The translations preserve these triples by construction.

Color point 0 separately and give every other point the same initial color. Refine a point's color by retaining its old color and recording the multiset of unordered color-pairs on the other two points in each of its 109 triples. Every automorphism fixing 0 preserves all initial colors. Inductively it preserves each refined color, since it permutes the incident triples and preserves the old colors on their other ends.

| Round | Distinct point colors |
| --- | ---: |
| 0 | 2 |
| 1 | 3 |
| 2 | 28 |
| 3 | 730 |
| 4 | 874 |
| 5 | 2,091 |
| 6 | 2,187 |

The final colors distinguish every point, so every automorphism fixing 0 is the identity. Composing an arbitrary automorphism g with translation by −g(0) fixes 0. Thus g translates by g(0). Translation fixes each direction and each signed triple sum because the field has characteristic three.

Two separate computations give all seven color counts. The first constructs the triples by a signed pair and its forced third point. The second constructs the 2,187 physical translates of each long primitive triple and the 729 vertical triples, checks all unordered pairs, and performs refinement on the bipartite incidence graph. It colors blocks by their three endpoint colors and points by the block-color multiset. These checks depend only on the original nine Bose rows, their phases and their specified triples.

Two horizontal calculations provide additional cross-checks. Of 288 normalized horizontal linear candidates coming from the 144 marked-cap affine self-correspondences and both signs, only identity preserves all 72 projected third-point multisets. Each of the three phase differences over a horizontal edge gives a distinct projected third fibre. Hence fixing all horizontal fibres forces preservation of all vertical differences. A separate intrinsic rooted-quotient refinement also distinguishes all 729 fibres.

Run `node verify-root-stabilizer.mjs root-stabilizer.json` in this directory to replay the computations. This is a symmetry theorem for the partial specimen. It does not decide existence of a completion.
