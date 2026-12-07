# The larger moving terminal order is even and lies just above a power of two

Consider a nonconstant positive affine family for @kamijyojapan's registered adjacent-support problem. Write \(k,j>0\) for the numbers of ordinary and exceptional moving marks, \(C,B\) for the stationary sets, \(c=|C|,\ b=|B|\), and \(M=k+c,\ N=j+b+2\). Thus \(M=|S|\) and \(N=|T|+2\). Let \(K=\min(k+1,j+3)=2^A\), \(Q=\max(k+1,j+3)=K+g\). The [endpoint results](TerminalFixedGrowth.md) give \(A\ge4,\ g\ge1\) and rule out \(g=1\). Both stationary sets have at least two marks. The results for positive affine families concern potential integer polynomial identities along rays, irrespective of the number of distinct velocities. The two registered residuals also allow isolated finite equalities.

**Theorem.** The larger terminal \(Q\) is even for every positive affine family. Both moving counts are odd. Under the registered odd total cardinalities, the smaller exact collision \(W_1(C)=W_3(B)\) has two even cardinalities. The [unrestricted parity completion](OddMovingCounts.md) uses @YizhiJiao's canonical two-count exclusion. For all cardinality parities the orders satisfy
\[
                    K<Q<2K,\qquad
                    g<2+\frac{K+A}{A-1}.
\]
In particular, \(K\) is the unique dyadic power immediately below \(Q\). The number of possible larger terminal orders \(Q\le X\) is \(O(X/\log X)\), uniformly over fixed marks, velocities and their multiplicities. For the registered problem the possible terminal gaps begin with \(2\) and then even gaps at least \(20\); every power-of-two gap at least \(4\) is impossible. At \(K=16\) every orientation fails. At \(K=32,64,128\) the only remaining gap is \(2\).

## Two inequalities from the least velocity

The [direct and reciprocal coefficient comparison](LinearCardinalityStrip.md) gives, without cardinality parity restrictions,
\[
 c<2^{1-\Delta}(b+3),\qquad b+2<2^{1+\Delta}(c+1),
 \qquad \Delta=\nu_2(j+2)-\nu_2(k).
\]
These compare the sums of the least-velocity dyadic weights and the sums of their reciprocals. Their common extrema in each normalization give the strict factor-of-two inequalities. We also use that paper's normalized [top factorial comparison](SharedPrefix121.md)
\[
 \tfrac12<2^{\nu_2((j+2)!)-1-\nu_2(k!)}
                  \frac{M^{\underline k}}{N^{\underline j}}<2 .
\]
Here the underline denotes a falling factorial. Denote binary popcount by \(s_2\), so that \(\nu_2(t!)=t-s_2(t)\).

**Smaller ordinary order.** Now \(k=K-1,\ j=K+g-3,\ d=j-k=g-2\ge0\). Since \(k\) is odd, \(\Delta\ge0\), hence \(c\le 2b+5\). The reciprocal top comparison and \(s_2(k)=A\) give
\[
 \frac{N^{\underline j}}{M^{\underline k}}
 <2^{d+2+A-s_2(j+2)}\le 2^{d+1} K .
\]
The quotient pairs the factors \((b+2+i)/(c+i)\) for \(1\le i\le k\). Each is at least \(1/2\), since \(c+i\le 2b+5+i\le2(b+2+i)\). The remaining \(d\) numerator factors are \(b+3+k,\ldots,N\), each at least \(K+4\). Therefore
\[
                        ((K+4)/2)^{g-2}<2^K K .
\]
In particular \((A-1)(g-2)<K+A\), including the empty product when \(g=2\).

**Smaller exceptional order.** Now \(j=K-3,\ k=K+g-1,\ d=k-j=g+2\). Here \(j+2\) is odd, so \(\Delta\le0\) and \(b+2\le 2c+1\). The top inequality gives
\[
 \frac{M^{\underline k}}{N^{\underline j}}
 < 2^{d+A-s_2(k)}\le 2^{d-1}K .
\]
Each of the \(j\) matched factors \((c+i)/(b+2+i)\) is at least \(1/2\). The remaining \(d\) numerator factors begin at \(c+j+1\ge K\), giving
\[
                        (K/2)^{g+2}<2^{K-4}K .
\]
Thus \((A-1)(g+2)<K+A-4\). Both estimates imply \(g<K\): for \(A\ge4,\ K\ge16\), already \((A-1)(K-2)\ge K+A\). At each dyadic size there are only \(O(K/A)\) integers in the resulting band. Summing the geometrically increasing dyadic shell bounds gives \(O(X/\log X)\). The earlier [odd-factorial test](EvenTerminalOrders.md) shows that a power-of-two gap at least four would require \(Q=2K\), now excluded. In particular no two distinct dyadic terminal orders can occur. These conclusions precede any use of parity.

## Odd larger order

In the smaller ordinary orientation, an odd \(Q\) gives \(\Delta\ge1\), hence \(c\le b+2\). Every paired factor in the preceding proof is now at least one. If \(g\ge5\) then \(d=g-2\ge3\); the resulting lower bound \(K^d\) contradicts the strict upper bound \(2^{d+1}K\), since \(K\ge16\). In the smaller exceptional orientation an odd \(Q\) gives \(\Delta\le-1\), hence \(b+2\le c\). Here \(d=g+2\ge3\), the matched factors are again at least one, and \(K^d\) contradicts the upper bound \(2^{d-1}K\). These estimates reduce an odd larger terminal to smaller ordinary \(g=3\), which requires odd \(A\ge5\) by [the smaller-ordinary theorem](SmallerOrdinaryTerminal.md).

At \(g=3\) in that orientation, \(k=K-1,\ j=K\). We have \(N\ge M+1\). If \(N\ge M+2\), cancellation gives
\[
  \frac{N^{\underline K}}{M^{\underline{K-1}}}
  \ge \frac{N^{\underline K}}{(N-2)^{\underline{K-1}}}
  =\frac{N(N-1)}{N-K}.
\]
The upper bound here is exactly \(2K\), since \(\nu_2((K+2)!)-\nu_2((K-1)!)=A+1\). The quotient is at least \(N\), so \(N<2K\). But \(N/(N-K)>2\) and \(N-1\ge K\), a contradiction. Hence \(N=M+1\), giving \(c=b+2\). The constant equality \(W_1(C)=W_3(B)\) contradicts @YizhiJiao's canonical theorem \(\texttt{no\_equal\_prime\_factor\_count\_collision}\), whose hypotheses impose no parity restriction. Thus the last odd order is excluded for all full cardinality parities. The [complete argument](OddMovingCounts.md) records the exact predecessor and an alternative proof of the recession dimension bound.

## The first gaps and small orders

For any even \(g<K\), put \(s=\nu_2(g)\). The necessary top residue is
\[
 f_A(g):=\prod_{i=0}^{g-1}\operatorname{oddpart}(2^A+i)
                 \equiv1\pmod{2^{s+1}} .
\]
When \(A\ge\lfloor\log_2(g-1)\rfloor+s+1\), its left side equals \(\operatorname{oddpart}((g-1)!)\) modulo that modulus, by cancellation of \(2^{\nu_2(i)}\) in each nonzero factor. Consequently the check at gaps \(4,6,8,10,12,14,16,18\) is finite including every \(A\ge4\); the only residue passes with \(g<K\) are \((A,g)=(4,10),(4,14),(5,12),(5,18)\). The order bounds and the finite small-order check below exclude all four. At gap two the test passes, since \(f_A(2)=K+1\equiv1\bmod4\).

For the registered cardinalities we may further use \(M,N\ge1000\). Indeed the [population strip and the all-height 2,001 census](LinearCardinalityStrip.md) rule out an unbounded family if either \(|S|\le1001\) or \(|T|\le999\). In the two quotient estimates above the exact extra factors are \(x^{\underline d}\), with \(x=N\) or \(M\), respectively. Use \(x\ge\max(1000,j+4)\) or \(x\ge\max(1000,k+2)\) before dividing by \(2^k\) or \(2^j\). The [integer replay](verify-moving-order-band.cjs) then gives the remaining gap sets below. It includes the full range \(2\le g<K\), the odd-part test, and the earlier smaller-ordinary exclusion at even \(A\).

| \(K\) | Smaller ordinary | Smaller exceptional |
|---:|:---|:---|
|16|none|none|
|32|2|none|
|64|none|2|
|128|2|2|
|256|none|2, 20, 22|

Every surviving gap-two family requires six distinct positive velocities at most \(76\) times its least velocity by [the independent coefficient proof](NearTerminalOrders.md). A listed gap is a necessary candidate, without any assertion of existence. The general \(Q<2K\) theorem replaces the earlier five-speed restriction for distant power orders and the registered parity theorem removes gaps three, five and seven at all speeds. The mask-distribution results concern formal candidates and can be applied conditionally to smaller bands, but the unconditional set of possible larger orders now has density zero.

The [independent Python replay](verify-moving-order-band.py) instead uses dyadic stripping of factorials, factorial-quotient products, direct comparisons on sampled full cardinalities, and a separate finite census of all 72 possible configurations below the analytic octave cutoff. Both implementations agree on the small-order and small-gap tables. [Exact receipts](moving-order-band-check.json)
