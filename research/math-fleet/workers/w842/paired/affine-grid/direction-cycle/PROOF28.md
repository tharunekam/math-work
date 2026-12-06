# Two 28-anchor cell bounds

## Status, provenance, and conclusions

This is a complete hand proof with an executed arithmetic and finite-field
audit. No Lean kernel receipt is claimed. The construction continues the
existing paired-edge framework with its prior @ordinarybob attribution;
no research-priority claim is made.

1. For a one-copy direction-pair construction over a field of characteristic
   different from 2 and 3, every 28-anchor subset has at most 17 full cells.
   No degree bound on the direction graph is needed.
2. If the direction graph is a matching, every 28-anchor subset has at most
   15 full cells. The proof of this second assertion only needs
   characteristic different from 3.

These imply hereditary internal palette gaps 342 and 346, respectively.
The intended new targets are 344 (gap 342 with a two-color shift) and 347
(gap 346 with a one-color shift). Capacity and finite all-total-color
completion are separate obligations. This checkpoint does not claim those
obligations have been checked or completed here.

## Model and notation

Each distinct affine-plane label has two A anchors. Each layer has private
B and C anchors and uses coordinates in two independent directions. There
is at most one layer for each unordered direction pair. A cell consists
of the two A anchors of its label and the B and C anchors at that label's
coordinate values. Any subset of the available cells can be retained.

For a 28-anchor selection, let t count fully selected A pairs. In layer i
let e_i count full cells and let b_i,c_i count selected B and C endpoints.
Write h_i=b_i+c_i, E=sum e_i, and H=sum h_i. Then

    2t+H <= 28,    e_i <= t,    e_i <= b_i*c_i.

A partly selected A pair contributes no full cell and only reduces the
available endpoint budget. A layer with no cells can be discarded.

A rectangle means a nondegenerate affine parallelogram. A pentomino means
five occupied cells in a 2 by 3 grid.

## Geometric facts used for the one-copy bound

In characteristic different from two, a rectangle determines a unique
unordered pair of side directions.

In characteristic different from two and three, a five-point set contains
at most two rectangles. To see this, choose two rectangle four-subsets
if there are two. Their common triple is noncollinear. Translation and
renaming that triple put their union in the form

    {0,u,v,u+v,u-v}

with u,v independent. Two other four-subsets contain the collinear triple
u-v,u,u+v. For the last four-subset {0,v,u+v,u-v}, the possible
opposite-vertex sum equalities force v=2u, v=0, or 3v=0. All are impossible.

A full six-point 2 by 3 grid also determines a unique direction pair.
Its three-point row direction is unique: any differently directed line
meets those two rows in at most two points. Two transverse translations
taking the same three-point row to the other would differ by a translation
preserving a three-point set. Summing that set makes three times the
difference zero, so the translations agree.

Consequently:

- Four selected labels permit at most one (e,h)=(4,4) layer.
- Five selected labels permit at most two positive layers with e=h.
  These types are exactly (4,4) and (5,5). A pentomino contains a
  rectangle with its own direction pair, so it must be counted together
  with ordinary rectangles. Distinct one-copy pairs consume distinct
  rectangles.
- Six selected labels permit at most one (6,5) layer.

The preceding checkpoint PROOF.md gives the same geometric facts in the
26-anchor setting. They have been restated here so the present argument
does not depend on an unstated counting assumption.

## First theorem: one-copy layers give E <= 17

The following elementary endpoint inequalities use e<=bc and
bc<=floor((b+c)^2/4). With h=b+c:

    e<=1  implies 2e<=h;
    e<=2  implies 3e<=2h;
    e<=3  implies 4e<=3h;
    e<=4  implies 5e<=4h+4R,
             where R indicates e=4 and b=c=2;
    e<=5  implies e<=h;
    e<=6  implies e<=h+I,
             where I indicates (e,h)=(6,5);
    e<=7  implies 5e<=6h;
    e<=8  implies 3e<=4h;
    e<=9  implies 2e<=3h.

For each line, the inequality is immediate once h is sufficiently large;
the smaller h follow from floor(h^2/4). For e<=5, positive equality e=h
has only types (4,4),(5,5). For e<=6 the only possible excess e-h is
one, at (6,5).

The t cases are as follows.

- t=0 gives E=0.
- t=1 has H<=26, giving E<=13.
- t=2 has H<=24, giving 3E<=48 and E<=16.
- t=3 has H<=22, giving 4E<=66 and E<=16.
- t=4 has H<=20 and at most one rectangle layer. Thus
  5E<=4H+4<=84, giving E<=16.
- t=5 has H<=18 and all deficits h-e are nonnegative. If E>=17,
  their total is at most one. At most two zero-deficit layers contribute
  at most ten cells; at most one positive-deficit layer contributes at
  most five. That would give E<=15, a contradiction. Hence E<=16.
- t=6 has H<=16 and at most one (6,5) layer, giving E<=H+1<=17.
- t=7 has H<=14, giving 5E<=84 and E<=16.
- t=8 has H<=12, giving 3E<=48 and E<=16.
- t=9 has H<=10, giving 2E<=30 and E<=15.
- t>=10 has H<=8. Each h_i<=8, so
  4e_i<=h_i^2<=8h_i. Therefore E<=2H<=16.

Thus E<=17 for every possible label count, without requiring a sparse
direction graph.

## A global pair-collision inequality for matching layers

Now assume that the direction graph is a matching.

For each selected endpoint in a layer, count the full cells using it.
If their number is r, that endpoint accounts for choose(r,2) unordered
pairs of labels. Let P_i be the sum of these pair counts over both
endpoint classes of layer i.

Two distinct affine labels share at most one coordinate in a given
layer. They share one precisely when their connecting direction is one
of the layer's two directions. A matching uses a projective direction
in at most one layer. Consequently the same unordered pair of selected
labels contributes to at most one P_i, and

    sum P_i <= choose(t,2).

For every nonnegative r, choose(r,2)>=r-1. This also holds for an
unused selected endpoint (r=0). Summing over all b_i+c_i endpoints gives

    P_i >= 2e_i-h_i.

We obtain the useful global bound

    2E <= H+choose(t,2).

It remains valid when some labels have no full cell in a particular
layer, when selected endpoints are unused, and when cells have been
deleted.

## Second theorem: matching layers give E <= 15

For t=0, E=0. For t=1,2,3,4,5,6, combining H<=28-2t with the
pair-collision bound gives the respective upper bounds

    13,12,12,13,14,15.

Only t=7 and t=8 can remain above fifteen.

### Seven labels: the unique critical budget is impossible

For e<=7, the only positive endpoint excesses e-h occur at

    (e,h)=(6,5) or (7,6),

and each excess is exactly one. A positive zero-deficit layer has
at least four cells and four endpoints.

The ordinary ratio 5E<=6H and H<=14 already give E<=16. Suppose E=16.
Then E-H>=2. At most two positive-excess layers can fit, since three
would require at least fifteen endpoints. It follows that H=14,
there are exactly two positive-excess layers, and every other layer
has zero deficit.

Two (7,6) layers leave only two endpoints, and a (7,6) plus a (6,5)
layer leaves only three. Neither remainder can support a positive
zero-deficit layer, so neither can reach sixteen cells.

The only remaining footprint is

    (6,5), (6,5), (4,4).

A full six-cell 2 by 3 grid has nine label-pair collisions:
two groups of three contribute 2*choose(3,2)=6, and three groups of
two contribute 3*choose(2,2)=3. A four-cell rectangle has four
collisions. The footprint therefore needs at least

    9+9+4 = 22

distinct unordered label pairs. There are only choose(7,2)=21.
This contradicts the matching collision inequality and proves E<=15.

### Eight labels: two dense grids cannot have disjoint direction pairs

For e<=8 the inequality 3e<=4h holds. Since H<=12, E<=16.
If E=16, equality forces H=12 and 3e_i=4h_i in every nonempty layer.
The only positive possibility is (e,h)=(8,6): the other integer
possibility (4,3) violates e<=bc<=2. Hence exactly two (8,6) layers
would be needed.

Their endpoint counts are 2 and 4, 3 and 3, or 4 and 2.
The two direction pairs would have to be disjoint.

First suppose one of the layers is a full 2 by 4 grid. It lies on
two parallel four-point row lines. A line in any other direction
meets those rows in at most two points, so that direction has at
least four projection classes on the eight labels. A second
six-endpoint representation either has a direction with two
projection classes, which must reuse the original row direction,
or has two directions with three classes, which is impossible.
Thus the second direction pair cannot be disjoint.

We may therefore assume both layers are 3 by 3 grids with one
point removed. Fix the first coordinate system and write its full
grid as A times B, where A and B each have three elements.
Consider a direction that is neither of the coordinate directions.
Every line of that direction has at most three grid points.

Moreover, there cannot be two parallel lines each containing three
grid points. If they were y=ax+b and y=ax+c, with a nonzero and
b!=c, their three-point transversals would give

    aA+b = B = aA+c.

Thus translation by b-c would preserve the three-point set B.
Summing the elements of B gives 3(b-c)=0, contrary to characteristic
different from three.

Accordingly, three parallel non-axis lines contain at most
3+2+2=7 grid points. They cannot cover the eight selected labels.
Neither direction of a second disjoint pair can have only three
projection classes. The second (8,6) layer is impossible, and E<=15.

### Remaining label counts

For t=9, H<=10 and 2E<=3H give E<=15.

For t=10, the same ratio 2e<=3h remains valid when e<=10:
if h>=7, then 2e<=20<=3h, and if h<=6, the product bound gives it.
Thus H<=8 implies E<=12.

For t>=11, H<=6. The inequality 4e_i<=h_i^2<=6h_i gives
2E<=3H<=18 and E<=9.

This completes the matching theorem.

## Components, deletions, and private color supports

For the one-copy theorem, each exceptional rectangle or full grid on
all t labels lies within one component. If five labels are split
among components, at most one component can contain four of them,
so the combined zero-deficit rectangle/pentomino count is still at
most two. The remaining inequalities use global t and H only.

For the matching theorem, every collision pair is a pair within one
component and is counted at most once there. Pairs in different
components are not counted, so summing over components preserves
the same global choose(t,2) bound. The eight-label exceptional grid
would contain all eight labels in one component.

Removing cells can only reduce full-cell counts and collision counts.
The theorems therefore allow disjoint components, possibly over
different permitted fields, retained-cell subsets, and isolated
padding anchors.

## Hereditary palette consequences

The paired-edge color construction has

    palette(S) = T(|S|)-2E(S),    T(s)=s(s-1)/2,

with edge-disjoint cell identifications and private cell colors.

For |S|<=26, the palette is at most T(26)=325. For |S|=27,
T(27)=351 is odd, so the palette is odd. At |S|=28, the one-copy
bound gives at least 378-34=344 colors, while the matching bound
gives at least 378-30=348.

A larger set contains a 28-subset and has at least as many colors.
Therefore the one-copy family excludes internal palette 342, and
the matching family excludes internal palette 346. This is the
precise hereditary input for targets 344 and 347; the full-total
realization obligations are deliberately separate.

## Executed audit and reproducibility

The self-contained bound28.mjs exports runBound28Audit(). Run:

    node --input-type=module -e "import('./bound28.mjs').then(m => console.log(JSON.stringify(m.runBound28Audit(), null, 2)))"

The exact source was executed in controller JavaScript V8 after
removing only ES-module export keywords. No native Node entrypoint
or Lean proof was run here.

The program independently enumerates all numerical layer footprints,
including nonminimal endpoint counts. Its one-copy upper-bound
relaxation uses at most one (4,4) layer for t=4, at most two positive
zero-deficit layers for t=5 (both rectangles and pentominos), and at
most one (6,5) layer for t=6.

For t=0,...,14 it obtains:

    generic:
    0,13,16,16,20,18,18,16,16,13,10,9,4,1,0

    one-copy geometric relaxation:
    0,13,16,16,16,16,17,16,16,13,10,9,4,1,0

    matching pair-bound relaxation:
    0,13,12,12,13,14,15,16,16,13,10,9,4,1,0

It finds exactly the critical seven-label footprint
(4,4),(6,5),(6,5), verifies collision lower bound 22>21, and finds
exactly the eight-label footprint (8,6),(8,6).

Finally it checks every normalized 3 by 3 grid minus one point over
F5, F7 and F11. Independent scaling and translation in the two
coordinates put any first grid into this normalization while
preserving the property that direction pairs are disjoint.

| Field | Eight-point configurations | Non-axis direction tests | Minimum projection classes |
| --- | ---: | ---: | ---: |
| F5 | 81 | 324 | 4 |
| F7 | 225 | 1350 | 4 |
| F11 | 729 | 7290 | 4 |

All 1,035 configurations pass. The full 2 by 4 cases are checked
separately, with coordinate sets {0,1} and {0,1,a,b}. Over F5, F7,
and F11 there are respectively 3, 10, and 36 normalized grids,
with 15, 70, and 396 non-row direction tests. Every tested non-row
direction has at least four projection classes. Thus all 1,084
normalized configurations, covering both dense eight-label grid
types, pass. The geometric hand proof explains
the conclusion over every permitted field; these checks are
supplementary and are not being used as an unproved generalization.
