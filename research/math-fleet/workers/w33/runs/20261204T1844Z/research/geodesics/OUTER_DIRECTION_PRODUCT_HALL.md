# Strict outer-direction optimality in a sign-twisted parity product

This gives a structural classification of the **outer** directions in
the Q5 witness product studied in `../overlap/q5-odd-core-product-normalization.md`.
The same product has an explicit improving horizontal direction and an
improving single star. Consequently it does not settle the total-defect
question for graphs normalized in all directions.

## A fractional matching lemma

Let `L` be a bipartite graph with sides `C,S`, and suppose every nonempty
`A subset C` satisfies `|N(A)|>|A|`. Then there is a nonnegative fractional
matching `F` supported on its edges with every `C` row sum one and every
`S` column sum `r_x<1`. To see this without a limiting argument, take a
rational `r<1` such that `|A|<=r|N(A)|` for all `A` (possible by strict
Hall and finiteness). Write `r=a/b`. Replicate each `C` site `b` times
and each `S` site `a` times, joining all corresponding copies of each
edge. Ordinary Hall gives a matching covering every `C` copy. Divide the
edge multiplicities by `b`; row sums are one and column sums at most `r`.

The same strict Hall hypothesis follows if `S` is the unique maximum
independent set of a bipartite link whose edges all cross `S,C`: otherwise
replace `N(A)` by `A` for a nonempty violating set of omitted sites.

## Product direction link

Use base cube coordinates `x` and outer cube coordinates `y`. In each
even `y`-layer use horizontal graph `H_0`, in odd layers use `H_1`.
Their common-edge graph `L=H_0 intersect H_1` is assumed to cross two
site sets `S,C`, with strict Hall from `C` to `S`. Give outer edges at
base site `x` signs `tau(x) sigma_a(y)`, where `tau=+1` on `S` and `-1`
on `C`. Assume the positive outer core signing is odd-faced, regular,
and has positive signed degree `lambda=sqrt(m)>1`. Its direction-a
link has strict Hall from its omitted site class `Y_-` to its retained
class `Y_+`; the proof is in `../overlap/regular-odd-direction-hall.md`.

Fix outer direction `a`. The product's retained sites are
`(S,Y_+) union (C,Y_-)` and its missing sites are
`(C,Y_+) union (S,Y_-)`. In every fixed outer site, each base common
edge is a legal link edge: its two transverse edges lie in opposite
`y`-parity layers and are both retained. In every fixed `x in S`, the
outer core's positive direction links are also product links. These two
types alone suffice; **no information on the complement-signing link
at `x in C` is needed**.

Take a strict fractional matching `F` on the base, with `C` row sums
one and `S` column sums `r_x<1`. Take a strict fractional matching `G`
from `Y_-` to `Y_+` in the positive core, with row sums one and column
sums `c_y<1`. Route a unit from every missing product site as follows.

1. At a missing `(x,y) in C times Y_+`, send the full unit horizontally
   by `F` to sites in `S times Y_+`.
2. At a missing `(x,y) in S times Y_-`, send mass `r_x` horizontally
   using the transposed column of `F` to `C times Y_-`. Send the
   remaining mass `1-r_x>0` vertically by `(1-r_x)G` to `S times Y_+`.

Each retained site in `C times Y_-` receives exactly one. Each retained
site `(x,y) in S times Y_+` receives

\[
r_x+(1-r_x)c_y<1.
\]

Every missing site sends positive mass to at least one of these latter
strictly unsaturated sites. Therefore a nonempty subset of missing
sites sends its full cardinality to retained neighbors of total capacity
strictly smaller than their cardinality: `|N(A)|>|A|`. A legal
independent-set replacement introducing `A` must remove every one of
those neighbors, so its size strictly decreases. Removing old sites
without introducing new ones also strictly decreases size. Thus the
current selection is the **unique** maximum cardinality choice in the
entire outer direction, before applying any energy tie-breaker.

## Exact Q5 base check and scope

For the frozen Q5 witness, `|S|=11`, `|C|=5`, and the twelve common
edges all cross this partition. Direct enumeration of the 31 nonempty
subsets of `C` gives the following minimum neighborhood ratios by size:

| `|A|` | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|
| Minimum `|N(A)|/|A|` | 2 | 3/2 | 5/3 | 7/4 | 2 |

Thus the base matching may use column capacity `r=2/3`, and the known
core theorem permits `c=(lambda-1)/(lambda+1)<1`. This proves unique
outer-direction optimality for all such core dimensions, including
the positive-defect case `m=16`. It does not repair the known horizontal
or star improvements. The finite base data can be replayed with
`check_product_base_hall.py`; `product-base-hall-checks.json` records
the input digest, all 31 neighbor sets, the exact ratios, and a passing
exit status. It is not a Lean verification.
