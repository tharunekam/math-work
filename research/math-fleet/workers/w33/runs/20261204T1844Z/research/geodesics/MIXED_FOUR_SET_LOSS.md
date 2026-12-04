# Mixed four-coordinate loss: three open root directions and one closed direction

## Scope and verification status

This note proves an exact finite combinatorial inequality. The mechanism
counts four-coordinate sets containing three open root directions and one
closed root direction. It is separate from the all-open four-set mechanism
reported in prior fleet note1112729. No claim of publication-level novelty
or solution of Erdős86 is made.

The local two-case classification has an independent 384-case integer
enumeration in `check_mixed_four_cube.py` and its receipt
`mixed-four-cube-checks.json`. `MixedFourCube.lean` expresses the same local
classification as finite Boolean propositions using `decide +kernel`; its
kernel verification is delegated to the parent and must not be presumed
from this note. The counting and charging theorem below is an ordinary
mathematical proof, not yet a Lean theorem.

## 1. Exact definitions

Work in a square-free increasing subgraph of an m-cube, rooted at the empty
set. Let A be its d open root directions and C the c=m-d closed directions.
For any vertex S, let O(S) be the retained outgoing directions.

An unordered pair {i,j} of directions absent from S is **eligible** when
i or j belongs to O(S). It is a two-step defect at S when eligible but
neither increasing two-step route from S to S+i+j survives. Write
b(S;i,j) in {0,1} for its indicator and

    B(S) = sum_{eligible {i,j}} b(S;i,j).

Square-freeness says at most one of the two routes survives. Therefore, if
r directions remain and e=|O(S)|, the exact number of retained length-two
paths from S is

    e(r-1) - binom(e,2) - B(S).                         (1)

Let w(S) be the number of retained increasing root-to-S paths. For |S|=2,
square-freeness gives w(S) in {0,1}.

We separate the initial defects by root-open/root-closed type:

    b0AA = sum_{{a,b} subset A} b(empty;a,b),
    b0AC = sum_{a in A, z in C} b(empty;a,z).

These sum to B(empty), since two closed directions are ineligible. At the
first layer put

    b1AAA = sum_{i in A} sum_{{j,k} subset A\{i}} b({i};j,k),
    b1AAC = sum_{i in A} sum_{j in A\{i}, z in C} b({i};j,z).

The labels describe the root type of the three distinct coordinates, not
the open degree at the singleton {i}. Ineligible pairs contribute zero.
Defects at {i} involving two closed directions are not needed here.

Define the mixed part of the second-layer defect total by

    D2mixed = sum_{|S|=2} w(S)
                 sum_{{j,k} disjoint from S,
                       |(S union {j,k}) intersect A|=3,
                       |(S union {j,k}) intersect C|=1}
                     b(S;j,k).

In particular D2mixed <= sum_{|S|=2} w(S)B(S). Defect incidences in this sum
belong to a unique four-coordinate set. The all-open analogue D2open uses
disjoint incidences, so mixed and all-open lower bounds may be added without
counting the same second-layer defect twice.

## 2. The exact finite inequality

For an integer r>=0 define

    f(2s)   = s(s-1),
    f(2s+1) = s^2.

Equivalently f(r) is the minimum of binom(a,2)+binom(r-a,2) over integers
0<=a<=r. Define

    H(2r+1) = (2r+1) f(r),
    H(2r)   = r [f(r)+f(r-1)]  (r>=1),
    H(0)    = 0.

For m>=4 and 3<=d<=m the following exact inequality holds:

    D2mixed
      + c(d-2) b0AA + binom(d-1,2) b0AC
      + c b1AAA + (d-2) b1AAC
        >= c H(d).                                      (2)

The result includes c=0, when its mixed lower bound is zero. For d<3 there
are no mixed four-sets, so the corresponding assertion is simply 0>=0;
there is no need to use coefficients involving negative d-2.

A convenient polynomial consequence, including all its finite boundary
terms, is

    H(d) >= d(d-1)(d-5)/16
           = d^3/16 - 3d^2/8 + 5d/16.                    (3)

The exact H(d) is always nonnegative. The polynomial bound is weak or
negative in the smallest dimensions and should not be used to claim a
positive defect there.

## 3. Local classification with no earlier defect

First assume B(empty)=0 and B({i})=0 for every i in A. Then every pair of
open root directions has exactly one successful order. It defines a
tournament T on A: i->j means the edge {i}->{i,j} is retained. For i in A
and z in C, the edge {i}->{i,z} is also retained.

Fix z in C. To each tournament arc i->j attach the bit

    x_ij(z) = indicator of the edge {i,j}->{i,j,z}.

Zero singleton loss forces the other two terminal edges into {i,j,z} to be

    {i,z}->{i,j,z}: 1-x_ij(z),
    {j,z}->{i,j,z}: 1.

Now fix a root triple i,j,k in A. It has one of two tournament types.

### 3a. Transitive root triple

Relabel it i->j, i->k, j->k. Write h for the edge {i,j}->{i,j,k}.
The other third-layer bits are then 1-h from {i,k} and 1 from {j,k}.
Put x=x_ij(z), y=x_ik(z), and v=x_jk(z). Let t_i,t_j,t_k,t_z denote the
four terminal edge bits, indexed by the coordinate omitted from their
source triple.

Requiring every eligible pair at all six rank-two vertices to have exactly
one successful two-step order is equivalent to the following rules. A row
with both coefficients zero imposes no equation; every other row has
right-hand side1:

    h*t_z + x*t_k,
    (1-h)*t_z + y*t_j,
    t_z + v*t_i,
    (1-x)*t_k + (1-y)*t_j,
    t_k + (1-v)*t_i,
    t_j + t_i.

The Boolean solutions are exactly

    x=1-h, y=h, v arbitrary,
    (t_i,t_j,t_k,t_z)=(0,1,1,1).                          (4)

For completeness, the last three always-eligible rows give
t_j=1-t_i, t_z=1-v*t_i, t_k=1-(1-v)*t_i. If t_i=1, consider h=0:
the second row forces t_z=1, hence v=0 and t_k=0. If x=1, the first row
then fails; if x=0, the fourth row fails. The h=1 case is symmetric using
y and the first/second rows. Thus t_i=0 and the other terminal bits are1.
The first, second, and fourth rows now force x=1-h,y=h. Conversely these
values satisfy all rows.

In particular, if the two labels on the source's outgoing arcs are equal,
at least one second-layer defect is unavoidable in this mixed four-set.

### 3b. Cyclic root triple

Relabel it i->j->k->i and put x=x_ij(z), y=x_jk(z), v=x_ki(z).
The third-layer edges into {i,j,k} are all1. Zero loss at the six pair
vertices gives

    t_z + x*t_k = 1,       (1-x)*t_k + t_j = 1,
    t_z + y*t_i = 1,       (1-y)*t_i + t_k = 1,
    t_z + v*t_j = 1,       (1-v)*t_j + t_i = 1.

Add the first two equations, and likewise the next two and last two. This
gives t_z+t_j+t_k=t_z+t_k+t_i=t_z+t_i+t_j=2. Hence the three open-coordinate
terminal bits agree, and Boolean values force them to be1 and t_z=0.
Substitution forces x=y=v=1. These values also suffice.

Therefore a cyclic root triple is forced bad whenever any of its arc labels
is zero. This is an additional useful loss statistic beyond the outgoing
fork count used for (2).

## 4. Counting the forced mixed four-sets

Fix the closed axis z. For each vertex i of T let

    r_i = outdegree_T(i),
    p_i(z) = number of outgoing arcs labelled1,
    q_i(z) = number of outgoing arcs labelled0.

Thus p_i+q_i=r_i. A pair of outgoing arcs of the same label determines a
unique transitive triple with source i. Different sources cannot count the
same transitive triple. By (4), all these triples are forced bad, so their
number is exactly

    F_z = sum_i [binom(p_i(z),2)+binom(q_i(z),2)]
          >= sum_i f(r_i).                               (5)

The consecutive slopes of f are 0,0,1,1,2,2,..., so its piecewise-linear
extension is convex. Since sum_i r_i=d(d-1)/2, discrete convexity gives
sum_i f(r_i)>=H(d): balanced tournament degree sequences attain the minimum
among integer sequences with that sum. No existence assertion about a
simultaneous tag construction is needed for this lower bound.

Different choices of z give different mixed four-sets. Hence at least
cH(d) mixed four-sets are forced bad.

To verify (3), use

    binom(p,2)+binom(q,2)
      = r^2/4-r/2+(p-q)^2/4 >= r^2/4-r/2.

Together with sum r_i=d(d-1)/2 and Cauchy-Schwarz this gives (3). It also
exposes the exact nonnegative root-degree-variance term:

    F_z >= d(d-1)(d-5)/16
             + (1/4)sum_i(r_i-(d-1)/2)^2
             + (1/4)sum_i(p_i(z)-q_i(z))^2.                (6)

Thus root-degree imbalance and tag imbalance improve this local lower
bound; they are not discarded as unquantified errors.

## 5. Earlier defects and exact charging multiplicities

Return to an arbitrary square-free graph. The successful two-step orders
on pairs in A form a partial tournament. Complete its missing arcs
arbitrarily to a tournament T. Define every x_ij(z) using the actual edge
{i,j}->{i,j,z}, including pairs whose orientation was added artificially.
The purely tournament argument still marks at least cH(d) mixed four-sets
as forced bad according to the monochromatic-source-arc rule.

Discard a marked mixed four-set if it contains an earlier defect that
invalidates the local classification. The exact upper bounds on how many
sets one defect can contaminate are:

| Earlier defect | Coordinates already fixed | Additional choices | Multiplicity |
| --- | --- | --- | --- |
| Root AA pair | 2 open | 1 other open, 1 closed | (d-2)c |
| Root AC pair | 1 open, 1 closed | 2 other open | binom(d-1,2) |
| Singleton AAA defect | 3 open | 1 closed | c |
| Singleton AAC defect | 2 open, 1 closed | 1 other open | d-2 |

The union bound therefore discards at most

    c(d-2)b0AA + binom(d-1,2)b0AC + c b1AAA + (d-2)b1AAC.  (7)

No other earlier defect can affect the restricted four-cube. In particular
a singleton defect involving two root-closed directions cannot be contained
in a mixed four-set with only one closed direction.

Every undiscarded marked four-set has the root tournament and all its
necessary third-layer patterns exactly as in Section3. At least one
eligible second-layer pair must therefore be a defect. Every pair vertex
S in a mixed four-set contains an open direction. Since all root AA and AC
defects in the four-set were excluded, its w(S)=1. Charge the marked
four-set to one of its defective incidences (S;{j,k}). This incidence
contributes one to D2mixed.

This charging is injective across marked four-sets: the charged incidence
reconstructs its unique four-set as S union {j,k}. A four-set with several
defects is charged only once. Thus (5), summed over closed directions,
minus the union-bound error (7), proves (2). No factor6, path multiplicity,
or additional overlap correction is hidden in the argument.

The same proof retains the stronger score F_z and the variance terms (6)
in place of H(d), or also counts the bad cyclic triples from Section3b.

## 6. An optional stronger bound for a regular root tournament

This section has an additional explicit assumption: the chosen completed
root tournament is regular, so d=2r+1 and every root outdegree is r.
For a fixed z, let Cbad_z count cyclic root triples having at least one
zero-labelled arc. If c_T(i,j) counts directed root triangles containing
the arc i->j, then

    Cbad_z >= (1/3) sum_{i->j labelled0} c_T(i,j),          (8)

because a cyclic triple has at most three zero arcs. These cyclic triples
are disjoint from the transitive triples counted by F_z.

For U=N_T^+(i), |U|=r, and a zero-labelled subset Z subset U of size q,
regularity gives c_T(i,j)=r-outdegree_{T[U]}(j). Also

    sum_{j in Z} outdegree_{T[U]}(j)
      <= q(r-q)+binom(q,2),

by separately counting arcs within Z and from Z to U\Z. Therefore

    sum_{j in Z} c_T(i,j) >= q(q+1)/2.                    (9)

Combining (5),(8),(9), the number of forced bad mixed four-sets for this z
is at least

    sum_i [binom(r-q_i,2)+binom(q_i,2)+q_i(q_i+1)/6]
      >= d L(r),

where

    L(r)=min_{q integer,0<=q<=r}
           [r(r-1)/2-r*q+(7q^2+q)/6].

An explicit weaker real-valued lower bound is

    L(r) >= r(r-1)/2-(6r-1)^2/168
            = 2r^2/7-3r/7-1/168.

Thus, under regularity, cH(d) in (2) may be replaced by cdL(r), or by its
nonnegative ceiling after the integral left-hand side is considered. The
leading term per closed direction is d^3/14 instead of d^3/16. The finite
error coefficients (7) are unchanged, provided the completed tournament
really is regular. No regular-completion assumption is silently applied to
an arbitrary partial tournament.

## 7. Scaling information for subsequent recurrence work

Under the bounded-rounding assumption d=2m/3+O(1), and hence
c=m/3+O(1),

    cH(d) = m^4/162 + O(m^3),
    c(d-2) = 2m^2/9 + O(m),
    binom(d-1,2) = 2m^2/9 + O(m),
    c = m/3 + O(1),
    d-2 = 2m/3 + O(1).

Under the weaker assumptions d/m approaching2/3 and c/m approaching1/3,
the corresponding errors are respectively o(m^4), o(m^2), o(m^2), o(m),
and o(m). A ratio limit alone does not imply the displayed bounded-rounding
errors.

These asymptotic displays summarize the exact formulas; they are not used
as an unproved replacement for the boundary terms. Formula (2), or (2)
with (6), is the appropriate input for a fully quantitative path-count
recurrence. It includes both earlier loss and later loss, and does not
assume the earlier losses vanish in an arbitrary graph.

Because the four-sets here contain exactly one root-closed direction, their
second-layer charges are disjoint from the all-open charges in prior
note1112729. Combining the two mechanisms is possible, but requires adding
their explicitly proved earlier-defect multiplicities as well.
