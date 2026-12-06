# Target 347: complete capacity and finite certificates

## Result and verification status

For every integer c>347, this packet constructs an exact c-coloring of the
countably infinite complete graph with no infinite vertex subset using exactly
347 colors.

The proof consists of the matching-direction cell theorem in PROOF28.md,
a uniform construction covering all sufficiently large full palettes, 4,499
homogeneous finite witnesses, and two explicit witnesses over F9. All finite
certificates and the exact final exported verifier have been executed and
checked in controller JavaScript V8. No Lean kernel acceptance is claimed.
The final native Node entrypoint is supplied for an independent replay;
it had not been run in Node at the time of this checkpoint.

This continues the existing W842 paired-edge and homogeneous-template work.
Retain the prior @ordinarybob attribution attached to that framework. This
packet makes no claim of research priority and is not an upstream submission.

## Files and commands

The implementation is matching347.mjs. It imports the already checked
homogeneous search and literal graph verifier, as well as bound28.mjs.
It contains all 490 exceptional homogeneous witnesses explicitly, rather
than depending on a transient search result.

Default complete verification:

    node matching347.mjs

Optional reproduction of the bounded searches that originally found the
exceptional homogeneous rows, followed by complete verification:

    node matching347.mjs --rediscover

The optional search can take substantially longer. Both routes verify the
actual certificates; the default route regenerates the 4,009 two-class
witnesses and reads the 490 explicit three-class certificates.

The imported source bindings are:

| Source | SHA256 |
| --- | --- |
| ../refined-246/verify246.mjs | da69592f1ced159dfdaf130b0a3b35221ca2a71d28a3ed2998791c5c6b85877b |
| ../../bounded-nine-model.mjs | 10a4901c7d92ded3335835ca017b55ab9aa1d5891f3e2fde3a0d2af8728c7c20 |
| ./bound28.mjs | 00a591b01042c7cfd9b995e358b5967e490a7a890f1a6adf53ea075f11fcf821 |

## The paired-edge coloring

Every affine-plane label has two A anchors. Each layer has private B and C
anchors and uses two independent coordinate directions. A cell consists of
the label's two A anchors and its B and C coordinate anchors.

For each retained cell (a0,a1,b,c), give a0-b and a1-c one new color,
and a0-c and a1-b a second new color. Different cells have disjoint
edge supports and private colors. All other finite edges get fresh colors.

On any selected s-anchor subset, the number of colors is

    T(s)-2E,    T(s)=s(s-1)/2,

where E is the number of fully selected retained cells. A double color
appears twice exactly when the entire corresponding cell is selected.
This explains the identity for every subset, including partially selected
cells; it is not only a count on the full graph.

Use a new baseline color on all edges involving an infinite tail, including
edges within the tail. Every infinite vertex subset contains infinitely many
tail vertices. Its palette therefore consists of the baseline color plus
the finite palette on its selected anchors.

Thus an internal palette gap at 346 excludes an infinite palette of size
347. A full finite palette k produces exactly c=k+1 colors.

## The matching-direction hereditary bound

PROOF28.md proves that a matching of direction pairs over a field of
characteristic different from three has at most fifteen full cells on
twenty-eight selected anchors.

The proof uses the global pair-collision inequality

    2E <= H+choose(t,2),    2t+H<=28,

where t counts fully selected A pairs and H counts selected layer endpoints.
A pair of labels can share an endpoint in at most one matching layer.
This handles t<=6. At t=7, the only possible sixteen-cell footprint would
be (6,5),(6,5),(4,4), which requires 9+9+4=22 distinct label-pair collisions
but only choose(7,2)=21 pairs exist. At t=8, two distinct dense (8,6)
layers would be necessary. The geometric argument excludes them.
The remaining t cases follow elementary endpoint inequalities.

For at most twenty-six selected anchors, there are at most 325 colors.
For twenty-seven anchors the palette is odd. For twenty-eight anchors,
the bound gives at least 378-30=348 colors. Larger sets contain a
twenty-eight-subset, and palette size is monotone. Therefore internal
palette 346 never occurs.

These statements allow selected label subsets, deleted cells, isolated
padding anchors, and disjoint components. They use the global label and
endpoint budget, not a sum of separate twenty-eight-anchor bounds.

## Capacity with selected field labels

For p in {5,7,11}, take the consecutive matching of all p+1 projective
directions. It has (p+1)/2 layers. Choose any m<=p^2 labels.

If lambda complete layers are present, they use 2p*lambda endpoints and
have lambda*m cells. A further partial layer with r endpoints, split as
floor(r/2) and ceil(r/2), supplies

    min(m,floor(r^2/4))

cells. The m labels can be chosen to attain that value: if m is at most
the partial rectangle size, choose all m labels inside it; otherwise include
the entire rectangle and extend the label set arbitrarily to size m.
Every complete layer uses every selected label.

The primitive construction therefore uses

    2m+2p*lambda+r

anchors and has

    lambda*m+min(m,floor(r^2/4))

cells, with lambda at most (p+1)/2 and a partial layer only when another
matching pair remains. Unused anchor allowance is filled with padding.

The program also permits one rational rectangular layer with a*b labels,
using 2ab+a+b anchors and supplying ab cells. It maximizes the valid
primitive constructions and then the sum of at most two disjoint primitives.

This is a lower-bound capacity certificate. Global optimality is not needed:
each selected descriptor is independently reconstructed and its actual cells,
coordinate injections, anchor budget, and disjoint edge supports are checked.

The audit covers 313 distinct primitive geometries, 89,143 cells and 356,572
cell-support edges. For every selected two-component certificate, the orders
and cell counts are checked to add exactly.

### Uniform order interval and infinite tail

The verified capacities satisfy:

- At order 253, capacity is 378. One explicit descriptor uses p=11,
  m=63 labels, five complete layers, and seventeen partial endpoints.
  The partial 8 by 9 rectangle can contain all 63 labels.
- For every order n from 254 through 507, twice the certified capacity
  is at least 3n. The minimum excess is three.

For any n>=254, write n=254q+r with 0<=r<254. Use q-1 components
of order 254 and one component of order 254+r. All these orders lie
in the verified interval. Their capacities add, giving total doubled
capacity at least 3n.

Let k>31626=T(252). Choose the least n with T(n)>=k and T(n) having
the same parity as k. Then n>=253. The deficit Delta=T(n)-k is even.
For odd n its same-parity predecessor is n-1, so Delta<n-1. For even n
the predecessor is n-3, so Delta<3n-6.

At n=253, the certified doubled capacity 756 is at least 753=3n-6.
For n>=254, the additive construction gives doubled capacity at least
3n. In either case there are enough cells to retain exactly Delta/2.
Coloring with those retained cells gives exactly k internal colors.

Hence every k>31626, and therefore every corresponding c=k+1, is covered.

## The finite residual list

The program enumerates every palette obtained by retaining any number of
cells in the certified constructions at orders 0 through 256.

Among 347<=k<=31626, exactly 4,501 internal totals remain. The largest
is 29,894. Each required full total is c=k+1. Their exact list is regenerated
from the capacity model, with SHA256

    60215f347c7add50040d4262e6312e1e3ea4d0db0e1469f24b073e330a0ee58c

The finite cases are covered as follows:

| Witness type | Cases |
| --- | ---: |
| Two homogeneous classes | 4,009 |
| Third class of size 1 | 366 |
| Third class of size 2 | 83 |
| Third class of size 3 | 31 |
| Third class of size 4 | 9 |
| Third class of size 7 | 1 |
| Explicit F9 paired-edge graphs | 2 |
| Total | 4,501 |

## Literal homogeneous witnesses

A homogeneous witness divides the finite anchors into at most three classes.
Each within-class edge role, cross-class edge role, and anchor-to-tail role
has mode zero, one, or two:

- Mode zero uses the common baseline color.
- Mode one uses one private shared color for that role.
- Mode two uses a fresh color for each finite edge or anchor attachment.

All edges within the infinite tail use the baseline. Private colors of
different roles are distinct.

For each class-occupancy vector, every selected anchor subset with those
occupancies has the same palette cardinality. Private colors count edges
or selected anchors; a shared role contributes exactly when its role is
nonempty. Thus class-prefix subsets represent all infinite-subset palettes.

The unchanged literal verifier assigns colors to the actual finite edges
and attachments. It checks the least prefix containing every color and
then computes all prefix palette counts by multidimensional prefix sums.
It verifies the full color total and the absence of 347 for every occupancy.

All 4,499 homogeneous graphs passed, on:

- 88,729,607 actual finite edges;
- 26,389,617 class-prefix palettes;
- maximum 417 anchors.

Their sorted six-column rows have SHA256

    64099d8b9af154aac0c9543098fa24aa0a28f90b927106f449fdfad7eab36f93

The 490 explicit exceptional rows are certificates, not assumed verdicts.
They are all passed through that same literal verifier. The optional
rediscovery function reproduces them with the exact earlier search helpers.

## The two exceptional F9 witnesses

The remaining full totals are 21,368 and 24,357. They are handled by an
explicit matching over F9 that excludes the characteristic-three obstruction.

### Exact field and matching

Represent F9 as F3[i]/(i^2+1). The polynomial has no root in F3, so the
quotient is a field. Encode a+b*i as a+3b for a,b in {0,1,2}. The program
also checks the field laws on all 729 triples and checks every nonzero inverse.

Represent projective directions by (1,s), for s=0,...,8, and direction 9
by (0,1). Use the matching

    (0,1), (2,3), (4,6), (5,7), (8,9).

All five coordinate maps are checked to be bijections on the 81 affine points.

### Why the characteristic-three obstruction is absent

The matching28 proof remains valid in characteristic three except for a
possible pair of dense eight-cell layers.

A full 2 by 4 grid causes no difficulty: it has two four-point row lines.
Every other direction needs at least four projection classes. A disjoint
second matching pair therefore cannot use only six endpoints.

Consider instead a 3 by 3 grid A times B with one point removed. If a
non-axis direction has only three projection classes on those eight points,
three parallel lines cover them. At least two of the lines must contain
three points. Their equations y=ax+b and y=ax+c give

    aA+b = B = aA+c,    b!=c.

Translation by b-c preserves B. In characteristic three a nonzero
translation has orbits of size three, so B is an affine F3-coset.
The same is true of A. The full nine-point grid is consequently an affine
linear image of F3^2 inside F9^2.

The only directions that can identify two of those nine points are the four
directions of its F3 projective subline. In any other direction the projection
is injective on all nine points, and on the eight selected points. Therefore
a second dense pair must use the other two directions of that same subline.

For four distinct projective directions represented by vectors a,b,c,d, use

    cr(a,b;c,d) = det(c,a)*det(d,b) / (det(c,b)*det(d,a)).

The cross ratio is invariant under an invertible linear change of coordinates
and under rescaling the representatives: the determinant factors cancel.
For the four directions of P1(F3), it is 2. Reordering the four directions
leaves that value unchanged in characteristic three. Thus a necessary
condition for the exceptional configuration is cross ratio 2 for the union
of two matching edges.

The ten cross ratios for the specified five matching edges, in lexicographic
edge-pair order, are

    8,3,8,6,6,3,7,8,8,3.

None is 2. No two edges of this matching form the exceptional F3 subline.
The same fifteen-cell bound therefore holds for this particular F9 matching,
including arbitrary selected label subsets and retained cells.

### Independent exhaustive geometric check

The program enumerates all 30 projective F3 sublines among the ten directions
and checks the ten matching edge pairs directly.

It also independently checks every normalized candidate eight-point grid:

- 8,820 configurations of a 3 by 3 grid minus one point;
- 560 full 2 by 4 configurations, including both orientations;
- 37,520 comparisons against another matching layer.

The normalization uses translation and common nonzero scaling, which preserve
the fixed direction matching. It does not use arbitrary independent axis
scaling that could change that matching.

In each 3 by 3 case, the first coordinate set is {0,1,a}, and the second is
{0,b,c}. In each 2 by 4 case, the two-point coordinate set is {0,1}, and
the four-point coordinate set is {0,a,b,c}. All distinct field-element
choices are enumerated. Every other layer requires more than six endpoints;
the observed minimum was eleven.

This is an independent finite check of the only exceptional geometric case,
in addition to the cross-ratio argument.

### Exact finite colored graphs

Order affine labels by x+9y, with x,y in {0,...,8}. Take the first stated
number of labels. All five layers are complete on that label set. Order
cells by matching layer and then by label, and retain the first stated count.
Use padding anchors to reach the specified full order.

| Full colors c | Anchors n | Labels | Available cells | Retained cells | Used anchors | Padding |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 21,368 | 210 | 58 | 290 | 289 | 206 | 4 |
| 24,357 | 224 | 62 | 310 | 310 | 214 | 10 |

The literal color assignment verifies

    1+T(210)-2*289 = 21368,
    1+T(224)-2*310 = 24357.

Every doubled color is checked to occupy two disjoint edges, every other
finite color occurs once, and cell edge supports are checked to be disjoint.
The two graphs have 21,945 and 24,976 finite edges. Their retained-cell lists
have SHA256 values

    c4d4e5d4324e69cdac944f7ce5df4c1fa57ce9865b7b17955b230ae63829460b
    e126c00699948942fbe9563a6240127c6e25f25a6d58875b8d78d59f7f3dea06

The hereditary cell theorem, now established for this F9 matching, proves
that neither graph has a selected finite subset with 346 internal colors.
Adding the baseline tail therefore avoids 347 on every infinite subset.

## Completion and practical limits

Every c>347 is now accounted for: the capacity construction handles all
large internal totals and every attained smaller total; the regenerated
4,501 residual totals are covered by 4,499 literal homogeneous witnesses
and the two explicit F9 graphs.

The full finite packet contains 88,776,528 finite edges in its literal
graph checks. The homogeneous-prefix count is reported separately because
the F9 graphs use the proved hereditary cell theorem rather than a claim
that all of their vertex subsets were brute-force enumerated.

The report binds the exact source, dependency hashes, regenerated totals,
witness hashes, arithmetic checks and field checks. Formalization in Lean
and any platform admission or publication are separate steps.
