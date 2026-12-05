# A 26-anchor bound for direction-cycle paired-edge constructions

## Status and scope

This is a complete hand proof of the hereditary cell bound below, accompanied
by a reproducible finite audit over F5, F7 and F11. It is not a Lean kernel
receipt. The checkpoint does not claim all-color completion for targets 296
or 297: capacity and the remaining finite total-color cases are separate work.

This refines the existing paired-edge research on W842. Retain the prior
@ordinarybob attribution attached to the underlying exact-palette framework;
this note makes no research-priority claim.

## Exact hypotheses

Work over a field F of characteristic different from 2 and 3. Labels are
distinct points of the affine plane F^2. Every label has two A anchors.

Let G be a simple graph on the projective directions of F^2. Assume that G
is triangle-free and has maximum degree at most two. For each unordered
direction pair in G there is at most one layer. The layer has its own B
and C anchors and uses affine coordinates in those two independent
directions. A label supplies at most one cell in that layer, at its two
coordinate values. Any subset of these cells may be retained.

A full cell means that both A anchors and its B and C anchors have been
selected. Let t be the number of labels with both A anchors selected.
For layer i, let b_i and c_i be its selected endpoint counts, h_i=b_i+c_i,
and e_i its full-cell count. Put H=sum h_i and E=sum e_i. On 26 selected
anchors,

    2t + H <= 26,    e_i <= t,    e_i <= b_i*c_i.

Partly selected A pairs only consume extra anchors, so ignoring them
weakens the budget safely. Layers with no cells may be discarded.

**Theorem. Every such 26-anchor selection has E <= 14.**

The theorem also holds for disjoint components satisfying these hypotheses,
possibly over different fields, with private layer endpoints and label
pairs in each component. The component issue is addressed explicitly below.

Here "rectangle" always means a nondegenerate affine parallelogram, not
a Euclidean rectangle. A pentomino is five cells in a 2 by 3 grid.

## Three geometric facts

### A. A rectangle fixes its direction pair

In characteristic different from two, a nondegenerate four-point
parallelogram has a unique pairing into opposite vertices. Its two side
directions are therefore unique. One-copy layers cannot use that same
rectangle with different direction pairs.

### B. Five points contain at most two rectangles

If two distinct rectangle four-subsets occur, their common three points
are noncollinear. After translating and renaming the common triple, the
five-point set is

    {0, u, v, u+v, u-v},

with u and v independent. Two of the other three four-subsets contain
the collinear triple u-v, u, u+v. The remaining four-subset is

    {0, v, u+v, u-v}.

Its three possible opposite-vertex sum equalities would respectively
force v=2u, v=0, or 3v=0. None is possible. Thus there are no third
or fourth rectangles.

A pentomino contains a rectangle using its own direction pair.
Consequently, distinct one-copy rectangle or pentomino layers on a
fixed five-point set consume distinct rectangles. There are at most
two such layers in total.

A five-point pentomino has a unique direction in which it lies on two
parallel lines: these contain three and two points. Two lines in any
other direction cover at most four of the five points.

### C. A full six-point 2 by 3 grid fixes its direction pair

The direction of its two parallel three-point rows is unique, since a
line in any other direction meets those rows in at most two points.

Suppose two transverse translations send the first three-point row
onto the second. Their difference preserves a three-point set.
Summing the three points gives three times that difference equal to
zero. Characteristic different from three makes the translations equal.
Thus the transverse direction, and hence the unordered pair, is unique.

## Elementary layer inequalities

Write h=b+c and assume e<=bc.

- If e<=1, then 2e<=h.
- If e<=2, then 3e<=2h.
- If e<=3, then 4e<=3h.
- If e<=4, then 5e<=4h+4R, where R=1 exactly when b=c=2 and e=4.
- If e<=5, then e<=h. Positive equality occurs only at (e,h)=(4,4)
  or (5,5).
- If e<=6, then e<=h except possibly (e,h)=(6,5), necessarily a
  full 2 by 3 grid. Positive equality e=h has types (4,4), (5,5),
  and (6,6).
- If e<=7, then 5e<=6h.
- If e<=8, then 3e<=4h.
- If e<=9, then 2e<=3h.

Each follows by separating the case h at least 2,3,4,5,5,6,6,6,6,
respectively, from the finitely many smaller h and using
bc<=floor(h^2/4). In the e<=8 inequality, for instance, h>=6 gives
3e<=24<=4h, while h<=5 gives the same inequality directly from
floor(h^2/4). This stronger eight-label inequality is needed below;
using only the e<=9 inequality would leave an unnecessary gap.

## The label-count cases

### t=0,1,2

For t=0 there are no full cells. For t=1, H<=24 and 2E<=H, so E<=12.
For t=2, H<=22 and 3E<=2H<=44, so E<=14.

### t=3

Here H<=20 and 4E<=3H<=60. If E=15, equality throughout requires
exactly five distinct layers of type (e,h)=(3,4).

If the three labels are collinear, each such layer is incident to their
line direction, and degree at most two allows at most two. If they are
noncollinear, such a layer uses two edge directions meeting at one of
the three vertices of their triangle. There are at most three possible
unordered pairs, even before using triangle-freeness. Five layers are
impossible. Hence E<=14.

### t=4

There is at most one layer with (e,h)=(4,4), by geometric fact A.
The local four-label inequality and H<=18 give

    5E <= 4H+4 <= 76,

so E<=15. If E=15, that rectangle layer is present and H=18.
After removing it, the remaining cells and endpoints have totals
E'=11 and H'=14.

Every remaining positive layer has h>=e+1 and e<=4. It takes at
least three layers to supply eleven cells, while the deficit budget
H'-E'=3 allows at most three. Therefore their exact types are

    (4,5), (4,5), (3,4).

Let the rectangle side directions be u and v. The other possible
directions determined by its four vertices are its two diagonal
directions u+v and u-v.

A (4,5) layer using all four labels has actual projection sizes 2 by 3,
unless one endpoint is unused and its actual projections are 2 by 2.
The latter repeats the already used rectangle pair and is impossible.
A genuine 2 by 3 representation pairs a side direction with a diagonal
direction.

The (3,4) layer uses a triangle among the rectangle's four vertices.
Its pair is either the already used side pair or a side-diagonal pair.
Again the repeated side pair is forbidden.

Thus the three additional layers require three distinct edges incident
to u or v. The rectangle edge uv already uses one degree at each of u
and v. Maximum degree two leaves room for only two additional such
edges in total. This contradiction proves E<=14.

### t=5

Every layer has e<=h. A positive zero-deficit layer is a rectangle
(4,4) or a pentomino (5,5). By geometric fact B, there are at most
two such layers, contributing at most ten cells.

Suppose E>=15. Since H<=16, the total nonnegative deficit H-E is
at most one. There is at most one positive-deficit layer, and it
contributes at most five cells. Reaching fifteen cells therefore
forces precisely

    (e,h)=(5,5), (5,5), (5,6),

with E=15 and H=16. This avoids a longer enumeration of deficit-one
partitions.

The two pentomino layers use all five labels. They have the same
unique two-projection direction d0, with their other directions d1
and d2. The edges d0d1 and d0d2 exhaust degree two at d0.

Consider the actual nonempty projections of the last five-cell layer.

1. If their sizes are 2 by 3, one selected endpoint was unused. The
   direction pair would be a third pentomino pair. Each such pair
   consumes a distinct rectangle, so geometric fact B rules this out.

2. If their sizes are 2 by 4, the two-projection direction must be d0.
   This would require a third distinct edge incident to d0.

3. If their sizes are 3 by 3, each of its directions has three
   projection classes on the five points. The three points on the
   original three-point row occupy those classes separately; the
   other two points occupy two existing classes. Pairing either
   direction with d0 therefore gives a pentomino. The only possible
   such directions are d1 and d2, since a third pentomino pair would
   require a third rectangle. The last layer must consequently be
   d1d2, forming a triangle with d0d1 and d0d2.

4. Projection sizes 1 by 5 would make all five labels collinear,
   contrary to their pentomino structure.

Swapping the two projections changes nothing. The list is exhaustive
because their product must be at least five and their sum at most six.
All cases are impossible, and E<=14.

### t=6

The only positive excess e-h is one from a full (6,5) grid.
By geometric fact C there is at most one such layer. Since H<=14,

    E <= H+1 <= 15.

Equality E=15 forces H=14, one (6,5) layer, and zero deficit in all
remaining layers. Those layers must contribute E'=H'=9. Their
positive zero-deficit types are 4,5,6; the only partition of nine
using these is 4+5. Thus the remaining layers are exactly one (4,4)
rectangle and one (5,5) pentomino. The possible (6,6) type has not
been omitted; it simply cannot occur in a sum of nine of this form.

Let d0 be the direction of the two original three-point rows of the
six-point grid. The five-point pentomino has three points on one
original row and two on the other. Its unique two-projection
direction is d0.

The rectangle must have two vertices on each original row, because
a nondegenerate parallelogram has no three collinear vertices.
The two same-row pairs cannot be its opposite-vertex pairs: an
affine functional taking values zero and one on the two rows would
give 0=2 from the opposite-vertex sum equality. Thus they are
opposite sides, and the rectangle pair also includes d0.

The grid, pentomino, and rectangle are three distinct one-copy
layers, all incident to d0. This violates degree at most two.
Hence E<=14.

### t=7,8,9 and t>=10

For t=7, H<=12 and 5E<=6H<=72, giving E<=14.

For t=8, H<=10 and the refined ratio 3E<=4H<=40 gives E<=13.

For t=9, H<=8 and 2E<=3H<=24 gives E<=12.

For t>=10, H<=6. Each h_i<=6, and

    4e_i <= 4b_i*c_i <= h_i^2 <= 6h_i.

Therefore 2E<=3H<=18 and E<=9. This completes every possible
t (automatically t<=13).

## Disjoint components and retained cell subsets

The proof does not sum separate 26-anchor bounds. It uses the global
t and H budget. Every exceptional pattern for t=3,4,5,6 contains a
layer using all t selected labels, which places those labels in a
single component. For the preliminary five-label zero-deficit count,
if labels are spread among components, at most one component can
contain four of them, yielding at most one rectangle layer; if all
five are together, geometric fact B applies. Thus the same proof
works for disjoint components, including different permitted fields.

Removing cells cannot create an extra rectangle or full grid and
can only decrease E. Selecting fewer available endpoint classes has
already been allowed throughout.

## Consequence for the palette

In the paired-edge coloring, a selected s-anchor set has

    colors = T(s)-2E,    T(s)=s(s-1)/2.

This uses private cell colors and the existing edge-disjoint cell
support rule. Each full cell merges two disjoint edge pairs; a
nonfull cell makes no identification within the selected subset.

For s<=24, there are at most T(24)=276 colors. For s=25 the palette
is even because T(25)=300. For s=26 the cell theorem gives at least

    T(26)-28 = 325-28 = 297

colors. A larger selected set contains a 26-subset, so palette
monotonicity gives at least 297 colors. Consequently no selected
subset has exactly 295 colors.

This supplies the hereditary internal gap used for shifts to 296
and 297. It does not, by itself, show that every required full
palette total can be realized. The separate capacity argument and
finite witnesses must be completed before an all-c claim.

## Reproducible numerical audit

The accompanying cycle26.mjs is self-contained and has no I/O or
dependencies. Its directions are (1,s) for s=0,...,p-1, followed by
(0,1), and its layers form the cycle on those p+1 directions.

Run:

    node --input-type=module -e "import('./cycle26.mjs').then(m => console.log(JSON.stringify(m.runCycleAudit(), null, 2)))"

The source was executed in the controller's JavaScript V8 environment
after removing only the ES-module export keywords. A native Node
entrypoint run and a Lean proof have not been performed here.

The first algorithm computes the exact endpoint optimum in each
layer by enumerating label subsets and their coordinate projections,
then combines layers by an endpoint-budget knapsack. It is exact:
every label subset gives an endpoint selection containing at least
those cells, while the full-cell set of any endpoint selection has
projections contained in its original endpoints and occurs in the
enumeration. Neither direction can increase the optimum improperly.

The second algorithm independently enumerates every actual B/C
endpoint-mask pair and counts full cells directly. It is compared
with the first on every normalized F5 critical configuration.

Only t=4,5,6 need normalized geometric checks. A critical t=4 set is
a rectangle. A critical t=5 set has two pentomino pairs; their common
three-point row is an arithmetic progression, so it normalizes to
{0,u,2u,v,u+v}. A critical t=6 set is a full 2 by 3 grid. Translation
and common nonzero scaling preserve the chosen direction cycle.

| Field | t=4 configurations | t=5 configurations | t=6 configurations | Maximum in each section |
| --- | ---: | ---: | ---: | ---: |
| F5 | 24 | 6 | 72 | 14 |
| F7 | 48 | 8 | 240 | 14 |
| F11 | 120 | 12 | 1080 | 14 |

There are 1,610 configurations in total. The independent F5 audit
covers all 102 configurations and all 1,024 endpoint-mask pairs per
layer, with exact agreement. These finite checks supplement the
general hand proof; they are not being substituted for it.
