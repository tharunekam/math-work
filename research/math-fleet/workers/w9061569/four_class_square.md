# Four-class square ledger and refined hub norm

W9061569 G23, 2026-12-10. Extends the prior three-class ledger, the odd-neighborhood matching bound, and the square-hub concentration/linear-gap/negative-mean results. W103's rounded-cut work and W18's centered adjacency estimate retain their prior attribution. These results concern actual graphs, not prescribed Gram candidates. No root solution or external novelty claim.

**Theorem 1 (four-class cost).** Let D>=6 be even, G simple C4-free on N=D^2 vertices with minimum degree at least D-1. Then the degrees are in {D-1,D,D+1,D+2}. Let l,m,h,j be their respective cardinalities, and delta=sum_v(g_v-D)=h-l+2j. With y defined below, the exact nonnegative budget is

    B = (D+3)m - 2D^2 + delta^2 - (3D+4)delta - (D^2-1)j >= 0.   (1)

In particular each degree-D+2 vertex consumes D^2-1 units of the strengthened parity ledger, independently of its leave degree. If m<=3D and delta>=0, then delta<=2D and j>0 implies m(D+3)>=3D^2-1. For D>=24 this requires m>=3D-8. For D>=10000, m<=74D/25 and delta>=-3D/250 imply j=0, without a separate maximum-degree hypothesis.

**Proof.** For original adjacency A, degree vector g, hollow leave L, leave degrees ell=L1, C4-freeness gives A^2=J+diag(g-1)-L. The disjoint two-step count yields (D-2)g_i<=N-1. Since (D-2)(D+3)=D^2+D-6>N-1 for D>=6, g_i<=D+2. Put x=g-D1, y=Ax+x-1, z=y+x, R=sum y_i^2, Y=sum y_i, Q=(x+1)^T L(x+1)>=0. Then

    Ax=(D-1)(1-x)-ell,     y=(D-2)(1-x)-ell,
    sum Ax=D delta+M2,     M2=sum x_i^2=N-m+3j,
    M3=sum x_i^3=delta+6j,     2h=N-m+delta-3j,
    Y=(D+1)delta-m+3j.

For a top vertex (x=2), Ax=-(D-1)-ell>=-g=-(D+2), hence 0<=ell<=3 and y<=-(D-2). For each high vertex (x=1), odd original degree gives ell>=1 by neighborhood matching, hence y<=-1. All other integer y satisfy y(y-1)>=0. Define S=R-Y-2h-(D-2)(D-1)j>=0: on H subtract 2, on the top class subtract (D-2)(D-1). The pointwise top inequality follows by multiplying the two nonnegative factors -y-(D-2) and -y+(D-1).

For completeness expand the norm. The Gram identity gives x^T A^2 x=delta^2+(D-1)M2+M3-x^T Lx. The row identity gives x^T Ax=(D-1)(delta-M2)-x^T ell and 1^T L1=(D-1)N-(2D-1)delta-M2. Expand ||Ax+x-1||^2 and add Q=x^TLx+2x^Tell+1^TL1. Cancellation gives

    R+Q=DN+delta^2-(2D+3)delta-(D+1)M2+M3
       =-D^2+(D+1)m+delta^2-(2D+2)delta-3(D-1)j.            (2)

Subtract Y, 2h, and (D-2)(D-1)j from (2): B=S+Q is precisely (1).

For the small-middle positive-surplus bound, suppose m<=3D and delta>2D. Then T=(D+1)delta-m>=0. Cauchy gives N R>=Y^2=(T+3j)^2, and Q>=0. Equation (2) implies the exact centered necessary inequality

    N[(D+1)m-N] >= 2(D+1)delta(N-m)+(2D+1)delta^2+m^2
                    +3N(D-1)j+6j T+9j^2.                   (3)

Every term on the right is nonnegative since m<=3D<=N/2. Keeping just the first term gives (D+1)delta<=2D^2+3D, hence delta<=2D by integrality, contradiction. Thus delta<=2D whenever delta>=0. Under this bound (3D+4)delta-delta^2>=0. If j>=1, (1) then implies m(D+3)>=3D^2-1=(3D-9)(D+3)+26, so m>=3D-8 (indeed the ceiling of the exact quotient).

For the negative range put w=-delta, 0<w<=3D/250. If j>=1, (1) gives

    m(D+3)>=3D^2-1-(3D+4)w-w^2
            >= (3-0.036144)D^2-0.048D-1.

But m<=2.96D gives m(D+3)<=2.96D^2+8.88D; their gap is at least 0.003856D^2-8.928D-1>0 for D>=10000. For nonnegative delta the preceding stronger bound also gives j=0 in this range. All decimal constants here and below are exact terminating rationals.

**Theorem 2 (strengthened actual-graph middle-class gaps).** For even D>=10^6 and minimum degree at least D-1 at N=D^2:

* mean >=D-1/(1000D) implies m>51D/25 (2.04D);
* mean >=D-3/(250D) implies m>2D.

Theorem 1 rules out the top class in either hypothetical counterexample. We can now use the prior exact three-class graph geometry, rather than assuming it as a hypothesis. In particular define T as the clean degree-D+1 vertices (sole leave neighbor in the low class), h0=|T|, t=h-h0, P the set of their low-class hubs, p=|P|, e the original edges from bad highs to P, S=R-Y-2h, B=S+Q, and W=-sum_{v in P}(Az)_v. The established commutator argument gives A1_P=1 on T and z=0 there. The existing original-incidence and propagation bounds, retaining the signed surplus, are

    4t<=B,  e^2<=t(e+p^2),
    (D+2)p<=2h0+2e+mD+S/2-(D+2)delta,
    W>=N-m+delta-B-(delta+4)p,                               (4)
    ||z||^2 = S+m-(D+2)delta+4 sum_H z+2 sum_M z.

The last identity is the earlier exact residual norm formula; sum_H z<=0. The new integer improvement uses the nonnegative product (y-K)(y-K-1) for every integer y,K. Therefore

    2K y <= y(y-1)+K(K+1).

On M, z=y, and sum_M y(y-1)<=S. For each positive integer K this yields the stronger **parameterized norm bound**

    K ||z||^2 <= (K+1) B + K(K+2)m - K(D+2)delta.            (5)

Instead of doubling B, one can choose K large while m is only linear. Also, Cauchy on the complement of T, where the inner product with z is unchanged, gives the sharpened inequality

    W^2 <= ||z||^2 (||A1_P||^2-h0)
        <= ||z||^2 [p(D+p-2)-h0].                           (6)

We only need the weaker W^2<=||z||^2 p(D+p) for the explicit corollaries below. Both refinements hold for all three-class square profiles, including large negative surplus; no assumption on the maximum leave degree is made.

First case: m<=2.04D, delta>=-0.001D. Put B0=m(D+3)-2N<=0.04001N. If delta>=0, (1) with j=0 and delta<=2D gives B<=B0-D delta. Hence delta<=0.041D, and reinserting this improves delta<=0.014D because 3D+4-delta>=2.959D. For delta<0 use w<=0.001D. In both cases B<=0.0431N. We have 2h0<=N: for delta<0 this is immediate, and otherwise m>=D from B>=0 and delta<=2D, so delta<=m. Since t<=B/4<=(0.104D)^2, e<=t+0.104Dp follows from e^2<=t(e+p^2). (If e>t+0.104Dp then e(e-t)>tp^2.) Insert in (4), use 2t+S/2<=B, and obtain

    (0.792D+2)p <= N+mD+B+(D+2)*0.001D <= 3.084101N.

Since 0.792*3.9=3.0888, p<=3.9D. For nonnegative delta rewrite (4) as

    W>=N-m-B0-4p+(3D+5-p-delta)delta
     >= (1-0.04001-0.914*0.014)N-(2.04+15.6)D >=0.94N.

For negative delta, W>=N-m-w-B-4p>=0.94N. Using K=100 in (5),

    ||z||^2 <=1.01 B+102m+(D+2)*0.001D <=0.045N.

Cauchy would require W^2<=0.045*3.9*4.9 N^2=0.85995N^2, less than 0.94^2 N^2=0.8836N^2.

Second case: m<=2D, delta>=-0.012D. For delta>=0 the previous three-class parity theorem gives delta=0 (which was already excluded). For delta<0, put w=-delta<=0.012D. Now B<=6D+(3D+4)w+w^2<=0.0362N, 2h0<=N, t<= (0.096D)^2. Equation (4) similarly gives e<=t+0.096Dp, hence

    (0.808D+2)p <= N+2N+B+(D+2)w <=3.048201N,
    p<=3.78D, W>=N-m-w-B-4p>=0.963N.

Equation (5) with K=100 gives ||z||^2<=0.049N. Thus W^2<=0.049*3.78*4.78 N^2=0.8853516N^2, less than 0.963^2 N^2=0.927369N^2. Both contradictions hold at D>=10^6 by the displayed rational bounds. The constants are conservative; the parameterized norm inequality permits future optimization.

## Exact controls and scope

The Python audit includes the actual degree-D+2 controls over prime fields 5 and 7. The D=6, N=36 control has (l,m,h,j)=(20,11,4,1), delta=-14, B=496; it exercises the top term but lies outside the large-order surplus hypotheses. The audit checks all five-point deletions from the GF(4) polarity graph, with 1,929 eligible square profiles, 1,533 nonempty clean-hub cases, 9,635 parameterized norm checks, 786,600 hypothetical handshaking-compatible profiles, and exact rational threshold checks. Positive controls are not large-order existence claims. Repeat execution is byte-identical. See audit JSON for all counts.

These are stronger restrictions on actual H2-band graphs at square order, now without a separate maximum-degree assumption when the minimum is D-1. They do not exclude witnesses with larger middle classes, substantially negative mean, or minimum degrees below D-1; nor do they eliminate regular witnesses. No universal forbidden-order or canonical theorem claim is made. The algebraic and finite-sum Lean auxiliary checker is separate from the complete graph-level proof.
