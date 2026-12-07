# Moving counts are odd in every positive collision family

Every nonconstant positive affine family satisfying \(W_1=W_3\) has an odd number of ordinary moving marks and an odd number of exceptional moving marks. The stationary supports and the full support cardinalities may have either parity.

This completes the odd-terminal step of [MovingOrderBand.md](MovingOrderBand.md). The additional input is @YizhiJiao's canonical theorem excluding a cardinality difference of two. Its actual statement has no parity hypothesis. The result also gives another proof of the earlier recession dimension bound in [RankOneCap.md](RankOneCap.md).

## Setting and existing inequalities

Write \(C,B\) for the stationary ordinary and exceptional supports, \(c=|C|\), \(b=|B|\), and \(k,j>0\) for the respective moving counts. A moving mark has weight \(2^e X^v\), where \(v>0\). Choose a positive integral parameter value as the origin, so all stationary and moving offsets are positive integers and the marks on each side are distinct. The identity is an equality of polynomials with positive coefficients.

Put
\[
 K=\min(k+1,j+3)=2^A,\qquad Q=\max(k+1,j+3)=K+g,
 \qquad M=k+c,\quad N=j+b+2.
\]
The earlier endpoint, empty-base and moving-count results give \(K\ge16\), \(K<Q<2K\), and exclude \(g=1\), independently of the total cardinality parities. The constant term is
\[
                              W_1(C)=W_3(B).
\]
The direct and reciprocal coefficient comparisons give
\[
 c<2^{1-\Delta}(b+3),\qquad
 b+2<2^{1+\Delta}(c+1),\qquad
 \Delta=\nu_2(j+2)-\nu_2(k).
\]
The normalized top factorial comparison gives
\[
 \frac12<
 2^{\nu_2((j+2)!)-1-\nu_2(k!)}
 \frac{M^{\underline{k}}}{N^{\underline{j}}}<2.
\]
These are the previously established inequalities of [LinearCardinalityStrip.md](LinearCardinalityStrip.md) and [MovingOrderBand.md](MovingOrderBand.md).

## Excluding an odd larger terminal

Suppose \(Q\) is odd.

If the smaller terminal is exceptional, then \(j=K-3\) and \(k=Q-1\) is even. Thus \(\Delta\le-1\), and the direct inequality gives \(b+2\le c\). Let \(d=k-j=g+2\ge3\). In the quotient \(M^{\underline{k}}/N^{\underline{j}}\), all matched factors are at least one and the remaining \(d\) factors are at least \(K\). The top comparison therefore implies
\[
                 K^d<2^{d-1}K,
\]
contradicting \(K\ge16\).

If the smaller terminal is ordinary, then \(k=K-1\), \(j=Q-3\), and \(\Delta\ge1\). Hence \(c\le b+2\). For \(g\ge5\), put \(d=j-k=g-2\ge3\). The reverse factorial quotient has matched factors at least one and \(d\) additional factors at least \(K\). Its upper bound gives
\[
                 K^d<2^{d+1}K,
\]
again impossible. Gap one was already excluded. The remaining odd possibility is \(g=3\).

At this gap \(k=K-1\), \(j=K\), and
\[
 N=K+b+2,\qquad M=K-1+c,\qquad N\ge M+1.
\]
The exact top inequality is
\[
                  \frac{N^{\underline K}}{M^{\underline{K-1}}}<2K.
\]
If \(N\ge M+2\), monotonicity of the denominator gives
\[
 \frac{N^{\underline K}}{M^{\underline{K-1}}}
 \ge
 \frac{N^{\underline K}}{(N-2)^{\underline{K-1}}}
 =
 \frac{N(N-1)}{N-K}>2K.
\]
The last strict inequality follows directly from
\[
 N(N-1)-2K(N-K)
       =(N-K)(N-K-1)+K(K-1)>0,
\]
since \(N-K=b+2\ge2\) and \(K\ge16\). Consequently \(N=M+1\), which is exactly \(c=b+2\).

The canonical theorem
\(\texttt{no\_equal\_prime\_factor\_count\_collision}\)
states that \(W_1(C)\ne W_3(B)\) whenever \(|C|=|B|+2\), for arbitrary finite supports. It contradicts the constant term above. This closes gap three without a total-cardinality assumption. [Exact canonical source, credited to @YizhiJiao](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R2.lean)

Thus \(Q\) is even. Both \(k+1\) and \(j+3\) are even, so \(k,j\) are odd. In the registered odd-cardinality problem this further makes both stationary cardinalities even.

## Consequence for the existing recession dimension theorem

Suppose a collision profile had at least two independent parameter directions and a direction in which every nonconstant mark increases. Let \(V\) be their span and let \(\mathcal K\subset V\) be the cone on which every mark coordinate is nonnegative. This is a full-dimensional pointed rational cone. The equality of the positive-coefficient Newton zonotopes ensures that each generator line occurs on both sides.

Choose a nonzero rational direction in the relative interior of a facet. The marks vanishing on this facet form one generator line, with positive ordinary and exceptional counts \(a,b\). The remaining counts are positive on both sides. The interior family and the family restricted to the facet are positive affine identities, with the facet's zero marks retained in its stationary bases. By the theorem just proved, both moving counts are odd in each family. Their differences \(a,b\) are therefore positive and even.

Negate the facet direction and add a sufficiently small positive multiple of an interior direction. Exactly the chosen line becomes positive, and every other nonconstant mark becomes negative. The highest Laurent coefficient therefore selects its \(a,b\) positive marks and uses the original globally fixed bases \(C_0,B_0\). The endpoint identity is
\[
 \operatorname{oddpart}(a!)W_{a+1}(C_0)
 =
 \operatorname{oddpart}((b+2)!)W_{b+3}(B_0).
\]
If the terminal orders differ, the earlier prime argument forces the smaller one to be a power of two. Both \(a+1,b+3\) are odd and at least three, so they must instead be equal. Thus \(a=b+2\), and the displayed identity reduces to
\[
                         W_{a+1}(C_0)=W_{a+1}(B_0).
\]

Moment evaluation at any positive integer order is injective on finite positive binary supports. At the first differing exponent \(e\), its difference has exact valuation \(e+\nu_2(a+1)\). Hence \(C_0=B_0\). The original positive interior family has constant term \(W_1(C_0)=W_3(B_0)\). Strict coefficient comparison on a nonempty common base forces \(C_0=B_0=\varnothing\), contradicting the earlier empty-base theorem. The recession dimension is therefore at most one.

This proof uses the existing mixed-sign endpoint formula and empty-base result, with the new unrestricted moving parity replacing the transverse coefficient comparisons. The finite-union-of-rays conclusion for fixed cardinalities remains the theorem already proved in [RankOneCap.md](RankOneCap.md). Rank-one families and isolated numerical collisions remain in the registered residuals.

## Exact arithmetic replay and scope

The verifier reconstructs moments in two ways, checks the falling-factorial cancellation and strict quadratic inequality on integer inputs, and tests the parity-free canonical obstruction on all support pairs in a fixed finite exponent range. Its numerical checks support the algebraic identities above. The universal argument uses those identities and the cited canonical theorem.

The original question and moment representation retain the credits of @kamijyojapan and @RoaringRagnar. The new final step explicitly uses @YizhiJiao's earlier canonical proof. The moving-order and recession arguments build on the existing W403 derivations and their independent reviews.

[Exact verifier](verify_odd_moving_counts.py) · [Replay receipt](odd-moving-counts-check.json)
