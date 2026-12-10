# Odd-square high-class saturation and deficit packing

W9061569 G23, 2026-12-10. Continuation of W103's rounded cuts and the later centered degree-class work. The conclusions apply to actual simple C4-free graphs; no root solution or external novelty claim.

Let D>=3 be odd, N=D^2, a=(D-1)/2, h0=Da, g_v the degrees, A the adjacency matrix and L the hollow zero-codegree leave. Define H={v:g_v>=D+1}, M={v:g_v=D}, h=|H|, m=|M|, E=sum_H(g_v-D-1). Write t=A1_H, j=h0-h, F=sum_v (t_v-a)(t_v-a-1), and Q=1_H^T L 1_H. Thus F,Q,E are nonnegative integers (Q counts ordered missing high pairs). No lower-degree assumption is used in Theorems 1 and 2.

## Theorem 1: exact boundary and central-class capacity

Always h<=h0 and

    (D-1) E + F + Q = j(D+j).                         (1)

In particular if h=h0 then every high vertex has degree D+1, every pair of distinct high vertices has exactly one common neighbor, and each vertex has either a or a+1 original neighbors in H. Let T={v:t_v=a+1}, U=V-T. Then |T|=h0, |U|=D(D+1)/2, and every middle vertex has all of its neighbors in U. Consequently

    m <= D+1.                                        (2)

If also the average degree is at least D, then necessarily m=D+1, all remaining vertices have degree D-1, and the total degree sum is D^3+1. Each vertex of U has exactly two neighbors in M, and the map from U to unordered pairs of M given by these two neighbors is a bijection. Every H vertex is isolated in the full leave, and

    L1 = (D-2)(D+1-g).                               (3)

These are necessary structural constraints, not a nonexistence assertion for the last equality case.

Proof: for ANY subset S of size h with t=A1_S and total degree sum (D+1)h+E, counting ordered covered pairs gives sum t(t-1)=h(h-1)-1_S^T L1_S. Subtract 2a sum t and add Na(a+1); expansion using D=2a+1 and h=Da-j gives (1). If the full H had at least h0+1 members, apply this identity to a subset of exactly h0+1, which has E>=0 and j=-1. The right side 1-D is negative. This proves the cardinal cap without requiring monotonicity of the quadratic.

At j=0, all three nonnegative terms in (1) vanish. Counting sum t=h0(D+1) shows |T|=h0. For v in M the identity A^2=J+diag(g-1)-L gives (At)_v=h0-(L1_H)_v. Since t=a1+1_T and a*g_v=h0, we obtain (A1_T)_v=-(L1_H)_v=0. All M-neighborhoods lie in U. If s_v counts neighbors in M, then sum_U s_v=mD and sum_U s_v(s_v-1)<=m(m-1). Cauchy implies (mD)^2<=|U|m(D+m-1). For m>0 divide by mD and substitute |U|=D(D+1)/2 to get (D-1)(m-D-1)<=0, hence (2). Equality forces s_v=2 for every v in U and all middle pairs covered; unique codegrees prove the bijection.

Writing delta=sum(g-D), since outside H union M all degrees are at most D-1, delta<=2h+E+m-N=m-D-2j+E. At j=0, delta<=m-D<=1. The handshake lemma makes delta odd (D^3 odd), so nonnegative delta forces delta=1, m=D+1 and all lows have degree D-1. Now A1_M=2 1_U=2(a+1)1-2A1_H, hence A(g-(D-1)1)=(D+1)1. The Gram row identity A g=N1+g-1-L1 rearranges to (3).

## Theorem 2: saturated positive surplus is impossible at high mean

Suppose j>=1 and

    D > max(j^3, 2j+1, j(j+1)+1).

If the average degree is at least D then E<=j-1. Thus the last arithmetically allowed high surplus at every fixed positive distance below the high-class cap is excluded, with no minimum-degree restriction. In particular this holds for growing j=o(D^(1/3)).

By (1), (D-1)E<=j(D+j)=(D-1)j+j(j+1), so E<=j. Suppose E=j. Then F+Q=j(j+1). Let r_v=max(a-t_v,0), T={v:t_v>=a+1}, and write t=a1+1_T+e. The negative part of e is r. Pointwise r_v(r_v+1)<=(t_v-a)(t_v-a-1), whence

    sum r_v(r_v+1)<=j(j+1),       sum r_v<=j(j+1)/2.   (4)

At every v in M, the same Gram row computation gives
A1_T(v)+j+L1_H(v)=-Ae(v)<=Ar(v). In particular Ar(v)>=j. Also handshake and the total degree upper bound above give m>=D+j+1. All original degrees are at most D+j+1, since E=j.

If any r_w>=j, (4) forces r_w=j and every other r zero. Every middle vertex is then adjacent to w. Since w has t_w=a-j high neighbors, disjoint from its middle neighbors, m<=g_w-t_w<=(D+3)/2+2j, contradicting D>2j+1.

Otherwise all r<=j-1. For j=1 this gives no middle vertices. For j>=2, every middle vertex has two or more positive-weight deficit neighbors. For any chosen positive r at one of those neighbors, its product with the sum of the others is at least r(j-r)>=j-1. Consequently the unordered weighted-pair mass in that neighborhood is at least j-1. Any pair of vertices is in at most one original neighborhood, by C4-freeness. Sum the inequality over M and use (4):

    m(j-1) <= sum_{u<v} r_u r_v <= (sum r)^2/2
            <= j^2(j+1)^2/8.

But (j+1)^2<=8j(j-1) for integer j>=2, so m<=j^3<D, contradiction. This second argument uses actual unique codegrees, not just the original one-vector cut.

## Theorem 3: local high-degree cap at linear distance from saturation

Fix an integer k>=0 and assume minimum degree at least D-k. If

    D>=4(k+1)(k+2),    32(k+1)^2 j<=D,

then maximum degree is at most D+floor((k+1)/2). In particular for k=1 or 2 there are no high surpluses at all in this range (E=0).

For a vertex of degree D+b with b>=1, disjoint two-step neighborhoods give
(D-k-1)(D+b)+(k+1)t_v<=D^2-1. Hence

    (k+1)t_v <= (k+1-b)D+b(k+1)-1.                   (5)

The same two-step count without its last term bounds b<=k+1 under the displayed threshold on D. If b>floor((k+1)/2), then b>= (k+2)/2 and (5) gives
a-t_v >= D/(2(k+1))-b-1/2+1/(k+1) >= D/(4(k+1)).
Its individual contribution to F is at least D^2/[16(k+1)^2]. But j(D+j)<D^2/[16(k+1)^2] when 32(k+1)^2 j<=D and k>=0, contrary to (1). No high-mean assumption is needed for this theorem.

## Genuine controls and scope

For every odd prime q, take the usual projective polarity on triples with symmetric bilinear form x*z'+z*x'-2y*y'. Delete its absolute conic. The remaining q^2 vertices have degrees q+1 on exactly q(q-1)/2 vertices (the lines disjoint from the conic) and q-1 on q(q+1)/2 vertices (the secants). Thus h=h0 is genuinely attainable for infinitely many D and min D-1, with total degree surplus -D. The boundary cannot simply be excluded in the unrestricted minimum-degree problem.

The exact integer audit checks 7,583 genuine C4-free square-order graphs, 724 attaining h0, 681 of these with a nonempty central class, 584 saturated positive-surplus budgets (420 single-deficit branch and 164 distributed branch), 59,529 central residuals and 56,598 local caps. The D=3, N=9 control with degree counts (g=2:4, g=3:2, g=4:3) has h=h0, m=2, delta=-1. A separate D=3 graph realizes j=E=1, F=2, Q=0 and one unit deficit, with delta=-3. No positive high-mean equality control is claimed. The Python audit ran twice byte-identically. Arithmetic threshold checks are not graph realizability tests.

For each fixed integer offset c>=0, D^2 is in the actual H2 band with k_original=D-c-1 (take odd D of the suitable parity if an additional degree parity restriction is needed). These results restrict high-class counts at those square orders, including arbitrary minimum-degree offsets, but do not rule out graphs far from saturation or regular witnesses. Root remains open. The graph proof is mathematical; the auxiliary Lean checker has separate receipts.
