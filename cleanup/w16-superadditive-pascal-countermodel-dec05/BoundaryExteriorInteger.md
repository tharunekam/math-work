# Discrete exterior moments and nonstar profile-family obstructions

Independent W16 cleanup, generation 12, run w16-exterior-integer-moments-20261206t0306z. This extends BoundarySparseCore.md (immutable source commit 4a8e7c0f0972b7a3de3d91a0db14c1e7cf11a9a5). It uses actual monochromatic cliques and true off-diagonal Ramsey capacities, not the stronger arbitrary-pin hypotheses. It does not assert an asymptotic separated-scale estimate or a solution to Erdős 77.

## 1. Exact discrete moment certificates on the exterior of a genuine clique

Let a red-K_r/blue-K_s avoider have n vertices, S a red clique of size m<r, U=V minus S of size h=n-m>0, and x_v=|N_R(v) intersect S| for v in U. Write X=sum x_v. For 1<=t<=m,

    sum_v choose(x_v,t)
       = sum_{P subset S, |P|=t} |U intersect N_R(P)|
       <= choose(m,t) [R(r-t,s)-1-(m-t)].                (1)

The m-t red clique vertices of S outside P belong to its common red neighborhood and have to be subtracted from the Ramsey capacity. The actual existence of S guarantees the bracket is nonnegative. The mixed-pin identity, with one *blue* pin b from S minus P, is

    sum_v choose(x_v,t)(m-x_v)
       = sum_{P subset S, |P|=t} sum_{b in S minus P}
            |U intersect N_R(P) intersect N_B(b)|
       <= choose(m,t)(m-t)[R(r-t,s-1)-1].                (2)

This also holds at t=0; s>=2. Unlike (1), a blue pin from the red clique leaves no other S vertices in the mixed common neighborhood. A blue clique of size s-1 there would extend with b, and a red clique of size r-t would extend with P.

The integer lower envelope in (1) is exact for each moment. If X>=L>=0, put L=h j+e, 0<=e<h. Then

    sum_v choose(x_v,t) >= h choose(j,t)+e choose(j,t-1). (3)

Indeed reduce entries one at a time to total L, which cannot increase the binomial sum. If a pair of entries u,v has u>=v+2, moving one unit from u to v cannot increase the sum: its change is choose(v,t-1)-choose(u-1,t-1)<=0 by Pascal's identity and monotonicity. This balancing strictly decreases the sum of squares of the entries, so it terminates at h-e entries j and e entries j+1. The displayed lower bound is attained for that profile. This proves (3) also for the zero binomial cases, with choose(n,k)=0 when k>n.

In particular the exact ordered-pair inequality for every integer j>=0 is

    2j L - h j(j+1) <= sum_v x_v(x_v-1)
       <= m(m-1)[R(r-2,s)-1-(m-2)]                     (4)

when m>=2. The left inequality also follows directly from (x_v-j)(x_v-j-1)>=0 for integral x_v. For arbitrary real x_v the latter fails inside (j,j+1); that integrality is the improvement over continuous Cauchy--Schwarz. Taking j=floor(L/h) gives the optimal lower bound for a prescribed total. In a true avoider the vertex degree lower bound a=max(0,n-R(r,s-1)) gives L=m max(0,a-m+1). Thus (1)--(4) are finite certificates from actual Ramsey numbers whenever the red clique exists. In a critical graph with m=r-1 such an actual clique is available from the earlier critical-cloning/coverage result. For m=r-1 all exterior profiles in fact have x_v<=m-1.

## 2. Strict finite improvement over the preceding exterior inequality

The known small inputs R(5,3)=14, R(4,3)=9 and R(6,2)=6 (see Radziszowski, Small Ramsey Numbers, DS1 revision 18, Table Ia, and the elementary R(r,2)=r) suffice for this illustrative test. They need not use the known value of R(6,3). See also https://www.cs.umd.edu/users/gasarch/COURSES/752/S26/BOOKS/RT.pdf section 2.

Suppose a 19-vertex red-K6/blue-K3 avoider existed. A red 5-clique exists by R(5,3)=14. Each red degree is exactly 13: the upper bound is R(5,3)-1 and the lower bound is 19-R(6,2). Thus m=5,h=14,X=45. Red edge codegrees are at most R(4,3)-1=8. The continuous exterior inequality of BoundarySparseCore.md is satisfied numerically (405<=406). In contrast (4), with j=3, gives

    102 = 2*3*45-14*3*4 <= sum_v x_v(x_v-1)
        <= 5*4*(8-3) = 100,

a contradiction. This is a direct discrete exterior certificate, not a new value of R(3,6), and not an improvement over all classical methods (the odd regular-degree parity test also excludes n=19).

## 3. A graph-specific capacity test beyond all one-pin mixed counts

Let U and S be disjoint vertex sets of a red-K_r/blue-K_s avoider. Suppose P is a red a-clique (0<=a<r) disjoint from U and every vertex of U is red to all of P. Fix 1<=b<s. For a b-subset T of U call it bad if the common blue neighborhood of T *inside S* contains no blue (s-b)-clique. Every actual blue b-clique T in U is bad, since any such common clique otherwise extends it to blue K_s. If Z hits every bad b-set, then U minus Z has no blue b-clique and no red (r-a)-clique. Hence

    |U| <= R(r-a,b)-1 + tau(bad b-sets),                 (5)

where tau is the minimum size of a vertex hitting set. The empty hypergraph has tau=0. This statement is valid for arbitrary anchors S, using genuinely monochromatic extension witnesses, not merely the size of their common neighborhood. In the case b=s-1, the extension test is simply nonempty common blue support in S. In particular, if s=3 and a=0, any family of pairwise-intersecting nonempty blue-support patterns forces its corresponding exterior vertices to be a red clique, so the total multiplicity of that family is at most r-1. The shared pin may differ for each pair.

This detects a strict gap even after enforcing *all individual* pure red and one-blue-pin mixed capacities, not merely their sums (1) and (2). Use the 18-vertex test with r=6,s=3, m=5, h=13. Index the red anchor vertices by bits 0 through 4, and use the following exterior blue-support masks and multiplicities:

    1:1, 2:1, 4:1, 5:1, 8:1, 11:2, 12:1,
    16:1, 17:1, 22:2, 24:1.

These 13 nonempty profiles give each anchor exactly five blue neighbors, hence satisfy the necessary anchor degree bounds 4<=deg_B<=5 from the known smaller Ramsey values. All 31 nonempty red-pin subset caps and all 80 one-blue-pin mixed caps hold individually. Explicitly, for any nonempty mask P of red pins the sum of multiplicities of B with B&P=0 is at most R(6-|P|,3)-1-(5-|P|). For each b not in P (including P empty), the sum of multiplicities of B with B&P=0 and b in B is at most 5-|P|=R(6-|P|,2)-1. This is checked directly by the included exact replay, using smaller values R(1,3)=1, R(2,3)=3, R(3,3)=6, R(4,3)=9, R(5,3)=14; the target R(6,3) is not an input.

But the four masks 11 (01011),17 (10001),22 (10110),24 (11000) are pairwise intersecting and have combined multiplicity 6. Their six vertices must be a red K6 by the triangle-free blue constraint, contradicting the target. Thus the entire proposed support table is unrealizable despite passing every individual pure/mixed capacity and hence all corresponding summed moments. This is a specific obstruction to moment-only realizability in an asymmetric Ramsey problem.

There is an important limitation for the diagonal parent: with a single red (k-1)-clique anchor and b=k-1, t-wise intersection for t=k-1 is no stronger than a globally shared pin whenever the group has at least k-1 vertices. If the global intersection is empty, select at most one vertex missing each of the k-1 anchor pins and extend this witness to k-1 distinct vertices. A larger anchor or a genuine multi-vertex common blue clique as in (5) is necessary for a new diagonal constraint from this family mechanism. No argument presently forces the desired family capacity at separated diagonal scales.

## 4. Reproducibility and formal status

check_exterior_integer.js was executed twice in the connector computation environment, once for initial testing and once for the committed readback data. The second exact result is exterior-integer-replay.json. It enumerates all 33,867 labeled simple graphs of orders one through six, all nonempty red cliques, exact pure and mixed incidences, all lower totals up to the actual total and all relevant t, integer tangents, and single-pin extension family tests. It also checks the explicit 13-profile countermodel and the strict integer example with known smaller Ramsey inputs. There were no failed assertions. The finite replay is a diagnostic, not a proof of the unbounded inequalities.

ExteriorIntegerAlgebra.lean contains four new scoped draft theorems: integer tangent, finite sum transfer, impossible 14-entry numerical profile, and common-pin family extension. The pinned checker must actually pass before any of them is described as Lean verified. The higher binomial moments, general multi-anchor hitting set argument and numerical Ramsey specialization above are written mathematics, not claims of kernel acceptance. Local Lean and independent parallel agents were unavailable. No stock upstream submission is justified. The primary W16 branch and its active owner were preserved; the full parent still has two unresolved obligations.
