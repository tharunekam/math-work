# Complementary core-degree transfer and first excess-core-size rigidity

Continuation of wrong_gap_pole.md and hole_collision.md, with their W18
centered-bound and W103 rounded-cut attribution preserved. This result
is not the full Ramsey root. In particular the new prime-order obstruction
does not cover arbitrary regular or irregular graphs.

## 1. Setting and local collision transfer

Let G be simple and C4-free. Use the extracted core T (size t, common
original degree g), ordinary vertices of degree k, and optional pole
having all its p neighbors in T and no ordinary neighbors. Let
u=t+1-k>=0. For any vertex v put a_v=|N(v) intersect T|. The ordinary
vertices split into holes H (a=0), private cells P_i (a=1 and unique
core neighbor i), and multi rows M (a>=2). Write h=|H|, r=|M|,
D=sum_{i in T} a_i=2e(T), and E=D+sum_{z in M}(a_z-1). The inherited
order ledger is

    N=t(g+1)+h-E-epsilon*(p-1),                          (1)

where epsilon is one if a pole is present and zero otherwise. It follows
by counting sum of the core degrees: tg=D+sum_i |P_i|+
sum_{z in M}a_z+epsilon*p.

We use the previously established caps a_i<=u for core vertices and
a_z<=u+1 for ordinary multi rows; these hold under the large-parameter
hypotheses of hole_collision.md. They can also be assumed directly.
The transfer below does not require either cap or constant core degree.

For a private row x in P_i, unique common neighbors imply

    a_i + sum_{z in M intersect N(x)}(a_z-1)
          <= u+|H intersect N(x)|.                      (2)

Fix z in M, and put F_z={i in T : a_i+a_z-1>u}. Its p_z private
neighbors occupy distinct cells: two neighbors in P_i would be two
common neighbors of z and i. Every such neighbor occupying F_z must
have a hole neighbor by (2). For each hole y, the pair z,y has at most
one common neighbor, so at most h of z's private neighbors occupy F_z.
Taking the union of its occupied cells and F_z inside T gives

    |F_z|+p_z <= t+h.

Since z has ordinary degree k and no pole neighbor, it has at most
a_z core neighbors and h+r-1 nonprivate ordinary neighbors, giving
p_z>=k-a_z-h-r+1. Thus the NEW transfer inequality is

    |{i in T : a_i>u+1-a_z}| <= u+a_z+2h+r-2.              (3)

Unlike the earlier cap on an individual core row, (3) controls the
number of high-core-degree rows by the complementary multi-row budget.

## 2. Aggregate order bound

Suppose r>0, A=max_{z in M} a_z, and the inherited caps hold.
Put b=u+1-A>=0 and f=|{i:a_i>b}|. By (3),
f<=u+A+2h+r-2. Splitting the core sum at b gives

    D<=b*t+(A-1)*f,
    E<=b*t+(A-1)*(u+A+2h+2r-2).                          (4)

For fixed u,h,r, the number of core vertices with a_i>b is bounded
independently of t. In particular a saturated ordinary multi row
(A=u+1) forces all but O(u+h+r) core vertices to be independent in
G[T] (that is, to have internal degree zero). The entire E budget
is then at most u*(2u+2h+2r-1), not of order t.

At the first excess-core-size boundary t=k (u=1), every ordinary
multi has a_z=2. Whenever r>0, D<=1+2h+r, E=D+r. With no pole,

    t(g+1)-1-h-2r <= N <= t(g+1)+h-r.                    (5)

With a pole subtract p-1 from both endpoints. This constant-width
order window holds even for positive bounded holes.

## 3. Exact composite-order obstruction at t=k, full private cover

Now suppose u=1, h=r=0, no pole, t>=2, g>=1, and N>2.
The core graph has maximum degree one, so it is a matching plus
isolated vertices, and D is even. If i,j form a core edge, P_i has
g-1 vertices. No edge from P_i to P_j is possible: i-j together with
such an edge would make a four-cycle. Every x in P_i has t-1 ordinary
neighbors and at most one in each private cell. It must therefore
meet every one of the t-1 allowed cells, including P_i itself.
The induced graph on P_i is a perfect matching, hence g-1 is even.
(The empty cell is even as well.)

Consequently even g forces D=0 and N=t(g+1); odd g makes
N=t(g+1)-D even. In both cases N is composite under the stated
nondegeneracy conditions. This excludes EVERY prime order for the
no-pole, full-private-cover u=1 profile, including arbitrary internal
core matchings, not merely independent cores. This advances the
previous boundary u=0, t=k-1. It does not exclude profiles with
holes or poles or larger u.

## 4. Near-full pole matching and parity

Let W=N(pole), Q=T minus W, q=t-p. Every vertex other than the
pole has at most one neighbor in W, by unique common neighbors
with the pole. Hence W induces a matching, the number X of W-Q
edges is at most q, and every ordinary multi has a_z<=q+1.
Writing D_W,D_Q for twice the internal edge counts of W,Q,

    D_W<=p, X<=q, D_Q+X<=u*q,
    D=D_W+2X+D_Q<=t+u*q.                                (6)

This bound is useful for u>1 with q bounded. In particular, when
p=t there are no ordinary multi rows, and T itself induces a
matching, regardless of u.

At u=1 and h=r=0, if a core vertex i is matched, the same
private-cell perfect matching argument shows that
|P_i|=g-1-b_i is even, where b_i=1 for i in W and 0 otherwise.
Thus for even g all core edges are within W (D<=p); for odd g all
are within Q (D<=q). In the odd g case the order satisfies

    tg+1 <= N=tg+q+1-D <= tg+q+1.                       (7)

For a full pole with odd g, D=0 and N=tg+1 exactly, even when
t=k rather than t=k-1. For even g a full core matching is possible.

## 5. Infinitely many mid-band orders excluded for these profiles

For fixed B,K, let m grow and take N_m=m^2+floor(m/2)+delta_m,
where delta_m is zero or one so N_m is odd. For all integers
a,b with |a|,|b|<=B,

    (m+a)(m+b)=m^2+(a+b)m+ab.

The distance of floor(m/2)+delta_m to any integer multiple of m
is at least m/2-1. Thus |N_m-(m+a)(m+b)|>K whenever
m/2-1>B^2+K.

In the extracted fixed-offset, near-minimal-support regime t,g
are sqrt(N)+O(1), and h,r,u and (if present) q are bounded.
For A=u+1, (1),(4) imply N=t(g+1)+O(1) without a pole
or N=tg+O(1) with a near-full pole. Thus the mid-band orders
exclude all these saturated-multi profiles for sufficiently
large m. At u=1 they also exclude all no-pole h=0 profiles:
if r>0 use (5); if r=0 use section 3 (even orders or exact
products). The odd-g h=r=0 pole profile is also excluded by
(7). These are infinite families of order exclusions for
particular graph profiles, NOT universal forbidden orders for
each c. Remaining u>=1 configurations can have an extensive
core matching or unsaturated multi rows; arbitrary degree
distributions and the regular case remain open.

## 6. Genuine finite-field controls for the first excess boundary

Take GF(q) of characteristic two, q>=4, and t distinct nonzero
labels x (t even if using a full core matching). Use vertices
i_x and private (x,y), y in GF(q), with i_x joined to its cell.
Join private (x,y),(z,w) when y+w=x*z. There is exactly one
neighbor per cell, including own, and no loops since x!=0.
Distinct private vertices in different cells have at most one
common private neighbor (the label is uniquely determined by
the difference of coordinates); in the same cell they share
only their core vertex. Core-private pairs have at most one
common neighbor, and different core vertices have none.

Choose either no core edges or a full core matching. Remove
the internal perfect matching in each unmatched private cell
and the complete cross-cell matching corresponding to every
core matching edge. Insert the chosen core matching. Every
private degree becomes k=t. A new common core neighbor of a
core-private pair can only arise in the matched partner cell,
where all private cross edges have been removed. Private-private
codegrees only decrease; core-core still have no common
neighbors. Hence no C4 is introduced. An optional full or
partial pole is safe: two of its core neighbors had no common
neighbor, and every nonpole vertex has at most one neighbor
among those core vertices.

With no pole, g=q for independent core and g=q+1 for fully
matched core; a full pole adds one to g. This realizes both
parity branches at arbitrary large scale. With q=64,t=62,
orders 4030 without pole and 4031 with pole occur, including
a full matching D=62. The partially covered pole examples
exercise (6), but have nonconstant core degree and are not
claimed to be extracted uniform-core profiles.

## 7. Verification

CoreDefectTransfer.lean contains seven audited auxiliaries
(cardinality of forbidden/occupied cells, scalar transfer,
aggregate defect, first-excess order, matching parity,
full-cover divisibility, near-full pole degree budget).
Actual strict checker run 48839121279, job 150173916879,
compiler source commit 001394f0e934c38b4e5280fb1e717260a7c323d5,
source blob 8a65044bfa64eee26a675e75077d97147135b4b8,
SHA256 9d7f74072e8770d957e897dea8f0ac4f09a9bb0fcc09211afe9e02ba37c9cc4b.
All seven accepted, zero exit, only permitted axioms. The full
graph-level extraction and finite-field construction above are
mathematical proofs, not yet formalized in Lean.

Exact local Python audit: 193 atlas graphs, 3 cubic graph
controls, 35 finite-field graph instances, 16612 marked profiles,
10360 transfer checks, 2844 positive high sets, 48 positive
hole collisions, 177 tight transfers, 6533 aggregate bounds,
1058 saturated multi checks (705 with positive core-degree sum),
587 first-excess multi order checks, 9920 pole degree budgets,
350 saturated-cell parity checks, 34 composite order profiles,
12340 mid-band integer arithmetic checks. The profile count is
not a count of distinct graphs. Two completed runs reproduce
bytes exactly. Audit source SHA256
16ba9fc251ddc37dc7bf1177b262efcd25ad193a3d2d04a86291d985610a4b31,
result SHA256
d4eafbd0fff41874c28cb757b17a75bfcd13023e73503f7ca2dfc3aac24d1c36.
The example label for the cubic triangle expansion was corrected from
atlas in the first archived audit; all assertion counts are unchanged,
and both corrected audit runs reproduce the same output bytes.
