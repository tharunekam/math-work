# Vertex-pattern replacement: a separated-scale census and a collision obstruction

2026-12-04. Written mathematical proofs, not Lean-kernel-verified. Full
Erdos77.erdos_77 remains open. This changes the preceding splice approach:
color all edges from a retained old vertex to a new block by ONE label,
or choose one individually feasible extension pattern per new vertex.
It avoids the unconditional one-vertex endpoint of independent edge
splicing. The second variant has an exact new obstruction below.

## 1. A maximum-order replacement inequality

Let C be a (k,k)-avoider of maximum order n=R(k,k)-1. Let 1<=s,t<=k-1
and write r=k-s+1, b=k-t+1, B=R(r,b)-1. For ANY disjoint old vertex
sets A,D with C[A] red-K_s-free and C[D] blue-K_t-free, we claim

    |A|+|D|+B <= n.                                      (1)

Take an avoiding graph H of order B with red clique cap r-1 and blue
clique cap b-1. Such an H exists by exact Ramsey attainment/minimality,
not an asymptotic hypothesis. Keep C[A union D] and H unchanged. Color
all edges from A to H red and all edges from D to H blue.

A monochromatic red K_k entirely in either block is impossible by the
two old avoidance properties (r<=k); a crossing red K_k has at most
s-1 retained vertices, all in A, and at most r-1 new vertices. Their
sum is k-1. The blue argument uses D,t,b. Thus the new graph is a
(k,k)-avoider, and its order cannot exceed n. This proves (1), including
s=1 or t=1 (the corresponding retained set must then be empty).
No assumption of independent cross-edge bits or one-vertex saturation.

Equivalently, for every partition of C's vertices into X (red labels)
and Y (blue labels), let tau_R(X,s) be the minimum number of vertices
to remove from X to hit every red s-clique there, and define
tau_B(Y,t) similarly. Then

    tau_R(X,s) + tau_B(Y,t) >= B.                         (2)

The hitting sets can be chosen separately because X,Y are disjoint.
Deleting one vertex per violation, using the checked deletion helper,
implies the weaker but explicit census

    r_s(C[X]) + b_t(C[Y]) >= B.                           (3)

Moreover every maximal family of vertex-disjoint labeled violations
has union meeting all violations and hence has size at least
ceil(B/max(s,t)). This is an integral transversal bound; it does NOT
assert the same lower bound for a fractional transversal.

For independent labels with arbitrary vertex-specific red probabilities
p_v, taking expectations in (3) gives

    sum_(S red s-clique) product_(v in S) p_v
      + sum_(T blue t-clique) product_(v in T)(1-p_v) >= B.  (4)

For s=t and m=k-s+1 this specializes, for every constant 0<=p<=1, to

    p^s r_s(C) + (1-p)^s b_s(C) >= R(m,m)-1.             (5)

In particular M_s(C)>=2^s(R(m,m)-1). At s=k-1, B=R(2,2)-1=1,
this recovers the earlier saturation census. At s=1, both counts are
n and (5) is equality. Unlike the one-vertex cover, (5) contains the
actual diagonal threshold at every intermediate scale. For s>=2,
minimize over p (both counts positive by the endpoint inequalities):

    r_s^(-1/(s-1)) + b_s^(-1/(s-1)) <= B^(-1/(s-1)).

Indeed the minimum of r_s p^s+b_s(1-p)^s equals the left-hand sum
raised to -(s-1), by the derivative or weighted Holder. AM-GM yields
r_s b_s >= 2^(2(s-1))*B^2. All these are LOWER constraints, not upper
census estimates.

## 2. Local unequal-size constraints for the splice incidence array

Fix a vertex v. Label its red neighbors red and blue neighbors blue,
and initially discard v. Apply (1) after deleting one point from
each labeled violation of sizes s,t. We obtain

    r_(s+1)(v) + b_(t+1)(v) >= R(k-s+1,k-t+1)-2,          (6)

where r_i(v), b_a(v) count cliques through v in the indicated color.
Reason: an s-clique inside the red neighborhood corresponds bijectively
to an (s+1)-clique through v; the analogous blue statement also holds.
The retained set had n-1 vertices before deletions. In fact the
stronger local transversal sum is at least B-1.

For i,a between 2 and k, put x=r_i(v), y=b_a(v), u=k-i, w=k-a,
L=R(k-i+2,k-a+2)-2. By setting the opposite index to k in (6), and
using b_k(v)=r_k(v)=0 and R(d,2)=R(2,d)=d, obtain x>=u and y>=w.
The elementary R(d,2) identity follows because a coloring with no
blue edge is all red and the all-red graph of order d-1 avoids both
targets. Therefore xy>=uw+min(u,w)*max(0,L-u-w): expand
(x-u)(y-w)>=0 and use x+y>=L. Summing over v proves

    I_C(i,a) >= n * [uw+min(u,w)*max(0,L-u-w)].            (7)

For i=a=s+1 with 1<=s<=k-2, the checked mixed-pin incidence identity
also gives I_C(s+1,s+1) <= (R(k-s,k-s)-1)*r_s(C)*b_s(C).
Consequently (7) can be used jointly with that existing inequality.
It does not reverse the inequality or bound the large clique census
above. In particular (7) alone cannot deliver the upper bound on
opposite edge loads needed by SpliceCovariance.md (3)-(5).

## 3. Endpoint-free randomized pattern splice

Let 3<=m<=k, B=R(m,m)-1, h=B-1<=n-1. Delete a set E of exactly h
vertices from C; call the retained induced graph G. A feasible pattern
P is a subset of V(G) specifying the red neighbors of one new vertex,
such that adding this single vertex preserves (k,k)-avoidance.
Every deleted vertex supplies a feasible pattern, as is immediate
from the checked ExtensionPatterns characterization. The family
of all such patterns is nonempty.

Take H an actual critical (m,m)-avoider of order B, disjoint from G.
For each vertex of H, independently sample a feasible pattern from
any fixed distribution mu. All old edges are preserved. For a red
i-clique S of G let q_R(S)=Pr_mu(S subset P), and for a blue i-clique
let q_B(S)=Pr_mu(S disjoint P). For i+j=k, the probability of a red
crossing witness is q_R(S)^j (blue analog). This uses independence
of rows, not of the bits within a row.

Both i,j are positive; j=1 contributes exactly zero by feasibility;
j>=m is absent by the cap of H. The total order is n+1, so every
interface contains a monochromatic K_k, giving the exact new constraint

    1 <= sum_(j=2,...,m-1) [
        r_j(H) sum_(red (k-j)-cliques S in G) q_R(S)^j
      + b_j(H) sum_(blue (k-j)-cliques S in G) q_B(S)^j ].  (8)

Thus the near-full endpoint of the earlier splice is removed, not
merely upper-bounded. There is also a direct two-pattern consequence
when h=1 and H is replaced by two vertices: any two feasible patterns
for C with one old vertex removed must share a red (k-2)-clique in
their red-neighbor sets AND a blue (k-2)-clique in their blue-neighbor
sets, because either possible color on the new edge would otherwise
produce an avoiding n+1-vertex graph. This includes two identical
patterns. It follows that for independent mu-patterns, each of
sum_(red S) q_R(S)^2 and sum_(blue T) q_B(T)^2 is at least 1;
the simultaneous red/blue witness union bound gives
sum_(red S, blue T disjoint) Pr_mu(S subset P,T disjoint P)^2>=1.
The feasibility and k>=3 hypotheses ensure these are well-defined.

## 4. Exact thinning and the duplicate-pattern barrier

The natural first test of (8) is uniform mu on the h deleted vertex
patterns (with multiplicity), with E a uniform h-subset of C.
For fixed i-clique S of C, conditional on S being retained,
X=|E intersect N_color(S)| is hypergeometric with population n-i,
success count d(S), and sample size h. Then q=X/h. For j>=1,

    E[q^j | S retained]
      = h^(-j) sum_(ell=1,...,min(j,h,n-i))
        Stirling2(j,ell) (h)_ell (d(S))_ell / (n-i)_ell.   (9)

Here (a)_ell denotes the falling factorial. Proof: X^j counts
ordered j-tuples with repetition; partition the positions by equal
selected vertices, choose distinct success vertices in order, and
use their hypergeometric inclusion probability. Multiply (9) by
choose(n-i,h)/choose(n,h) for unconditional survival. Omit terms
with zero survival probability instead of conditioning on them.
The checked common-neighborhood theorem gives d(S)<=R(j,k)-1
when i=k-j; no unverified asymptotic estimate was used.

Important: even though the j=1 endpoint in (8) vanishes, the
ell=1 (duplicate old pattern) term at j=2 ALREADY makes this
averaged first-moment strategy ineffective at separated scales.
This is not a crude clique upper envelope.

For one edge of H in a fixed color and one (k-1)-clique Q of C in
that color, there are k-1 choices of v in Q to be the duplicated
deleted vertex. If v is deleted and Q\{v} retained, both H endpoints
choosing v's pattern (probability 1/h^2) give a crossing K_k.
These choices count the appropriate terms in the expected witness
count, including possible distinct deleted vertices for the same
retained clique. Put

    rho = choose(n-k+1,h-1)/choose(n-1,h-1),

the probability that the k-2 other specified vertices stay retained
conditional on v being deleted, with rho=0 if insufficient space.
The exact expected contribution of these j=2, duplicate-index witnesses is

    rho*(k-1)/(h*n) *
      [r_2(H)*r_(k-1)(C)+b_2(H)*b_(k-1)(C)].            (10)

Each color covers every vertex of actual critical C by the checked
cloning/critical-cover theorem. Consequently (k-1)r_(k-1)(C)>=n and
(k-1)b_(k-1)(C)>=n. Since H has B vertices and h=B-1, (10) is at least

    rho*choose(B,2)/h = rho*B/2.                         (11)

If h=o(n/k), then rho>=1-(k-2)(h-1)/(n-1)=1-o(1).
In particular whenever (k-2)(h-1)<=(n-1)/2 and B>=5, (11)>=B/4>1.
Thus in this genuinely separated regime, the *averaged* RHS of (8)
cannot be made <1 by the uniform deleted-pattern experiment, for ANY
choice of H of order B, including either color orientation. The
obstruction comes from actual global critical coverage and collisions,
not from an envelope replacing the real clique counts.

Stronger typical-instance statement: choose in advance one red and
one blue (k-1)-clique through each v. Conditional on v deleted, each
chosen clique has the other vertices retained with probability rho.
The expected fraction of deleted vertices whose designated witness
is lost in at least one color is at most 2(1-rho). Markov implies
that this fraction is o(1) with probability 1-o(1) if h=o(n/k).
For such a deletion, every H edge has at least (1-o(1))h deleted
vertices giving a surviving duplicate witness of its color; hence the
conditional j=2 collision contribution alone is at least
(1-o(1))*B/2. This does not rule out deliberately chosen atypical E
or distributions on genuinely new feasible patterns. If every
deleted vertex has a surviving witness in both colors, even arbitrary
independent weights on just those h indices fail: sum mu(v)^2>=1/h.

Next exact obstruction: avoid this birthday-collision cost by
constructing enough genuinely different feasible patterns or a
coupling of rows with suitable joint probabilities. A coupling cannot
just be a uniform injection into h deleted indices, because B=h+1.
One extra pattern, and control of its joint same-color common
neighborhoods with the existing patterns, is required. Neither (8)
nor (11) establishes such a pattern. They also do not exclude all
correlated choices or prove that the roots have a unique cluster point.

## 5. Independent finite checks and scope

For the locally saturated grid of k-1 red cliques each of size k-1,
write d=k-1. In the symmetric s=t case the minimum deletion to obtain
the partition in (1) is exactly (d-s+1)^2=(m-1)^2. Indeed the blue-labeled
part occupies at most s-1 rows; in every other row the red-labeled
part has at most s-1 vertices. The bound is attained by taking s-1
whole rows blue and s-1 vertices from every other row red. For m=4
and k>=4 this costs 9, but B=R(4,4)-1=17. This is a sharp illustration
of why maximum order, rather than local saturation, is essential.
No new Ramsey record is claimed.

As a numerical check, enumerate the Paley graph on Z/17Z, with red
differences nonzero quadratic residues. It has 68 edges and 68
triangles of each color, zero monochromatic 4-cliques, and uniform
local counts (8,8) at size 2 and (12,12) at size 3. Exhaustively
enumerating red-s-free vertex subsets and computing the largest
blue-s-free subset of their complements gives minimal deletion
11 for s=2 and 1 for s=3. The required lower bounds are R(3)-1=5
and R(2)-1=1. This check is reproducible in vertex_pattern_test.py;
it is not a Lean verification or evidence of a new record.

Input commit f2d94cf0edc9466e95d94cce951db334b4dcd00b. The prior
CHECKPOINT_INVENTORY at 42953bd31a6594aa198a65f5035f7feef97fd6f1
lists SHA256 digests for all 14 verified helper pairs; both complete
recursive Git trees were fetched and all 28 source/receipt blob IDs
matched. Reviewed the exact exit-zero receipts for Ramsey attainment,
cloning, deletion, common neighborhoods, coupled moments, mixed
moments, and saturation. No new Lean run: this environment has no
lean/lake/elan or previous workspace; direct GitHub git fetch failed
DNS resolution. The new Lean file is a draft of the row-splice cap
lemma, deletion integration and algebraic collision floor. It is not
added to verified_helpers; no independent subagent was available.
The two holes in Target.lean remain. No upstream proof, checker
verdict, or publication-ready marker.
