# A linear strip for unbounded collisions and finiteness at fixed mover count

Write \(m,n\) for the full ordinary and exceptional cardinalities and \(N=n+2\). Every unbounded positive collision family satisfies
\[
                              \tfrac12N<m<2N .
\]
For every fixed odd pair \((m,n)\) with **either \(n\le999\) or \(m\le1001\)**, every numerical collision has an explicit finite upper bound on its height. The bound can depend on both counts. For fixed \(j\), the number of **moving** exceptional marks, only finitely many total order pairs can support a ray, with an effective algorithm to bound them independently of all exponents and all fixed bases.

### Two reciprocal sums at the least velocity

Let \(k,j>0\) count positive velocities and \(C,B\) be the fixed bases, of sizes \(c=m-k\) and \(b=n-j\). Write
\[
                 G_A(d)=\frac{d W_{d+1}(A)}{W_d(A)}
                       =d+|A|-\delta_A(d),
                 \qquad 0\le\delta_A(d)<1/d.
\]
Indeed weigh each subset \(I\) by \((d)_{|I|}\prod_{w\in I}w\). The quotient is \(d+\mathbb E|I|\). Conditional on all other inclusion choices, the omission probability at a mark \(w\) is \(1/(1+(d+|I_{\rm other}|)w)<1/(dw)\). Distinct positive dyadics have \(\sum1/w<1\), proving the bound on the expected omitted count.

The two sides have the same least positive velocity. At that degree the coefficient equation is \(W_2(C)D_S=3W_4(B)D_T\), where \(D_S,D_T\) are the sums of the direct weights in the respective minimum groups. All multipliers are odd, so those groups have the same **least offset**. Their reciprocal sums \(R_S,R_T\) consequently have quotient strictly between \(1/2\) and 2: both sums start with the same largest reciprocal and are strictly below twice that term.

At the top degree minus this minimum velocity, omit exactly one minimum-group mark. Dividing by the top coefficient gives
\[
 \rho:=\frac{R_S}{R_T}
      =\frac{G_C(k)}{G_B(j+2)}
      =\frac{m-\delta_C(k)}{N-\delta_B(j+2)},\qquad \tfrac12<\rho<2.
\]
Integrality already yields \(m\le 2N,\ N\le2m\), both strict for odd \(m,n\).

### Strict endpoints at arbitrary parity

For the general strict inequalities the same top-minus comparison gives
\(\max S_{\min}-\max T_{\min}=\Delta=v_2(j+2)-v_2(k)\), by the valuation of each reciprocal sum. The direct sums and the constant equality \(W_1(C)=W_3(B)\) give
\[
 2^{\Delta-1}<D_S/D_T=G_B(3)/G_C(1)<2^{\Delta+1}.
\]
In particular \(c<2^{1-\Delta}(b+3)\) and \(b+2<2^{\Delta+1}(c+1)\).

If \(k<j+2\), the [endpoint theorem](LogarithmicVelocityRank.md) makes \(k+1\) a power of two. Then \(k\) is odd and \(\Delta\ge0\), so \(m<j+1+2(b+3)<2N\), using [\(j\ge13\)](FiveImpossible.md). The only possibility with \(k>j\) in this branch is \(j=k-1\). The normalized factorial multipliers agree because \(k+1\) is a power of two. The [base lift](SevenImpossible.md) has terminal orders \(k+1,k+2\) of differing valuations and forces the unique, empty bases. The [empty-base theorem](FourPositiveHeights.md) excludes this case.

If \(k>j+2\), then \(j+3\) is a power of two, so \(j\) is odd and \(\Delta\le0\). Thus \(N<j+2(c+1)<2m\). Equality \(k=j+2\) was already excluded.

For the other direction in each branch use the proven [reciprocal correction ratio](SharedPrefix121.md)
\[
 \tfrac12<Z=
 2^{v_2((j+2)!)-1-v_2(k!)}\,\frac{m^{\underline k}}{N^{\underline j}}<2.
\]
Indeed this ratio is \(Q_c(C)/Q_m(C)\) times \(Q_N(B)/Q_{b+2}(B)\), with \(Q_p=1+\sum_{i\ge1}e_i(2^{-A})/p^{\underline i}\). The first factor is between 1 and 2 and the second between \(1/2\) and 1, since all the base terminal orders are at least 2.

When \(k>j+2\) and \(m\ge2N\), splitting off the first \(j\) factors gives \(m^{\underline k}\ge2^j N^{\underline j}(k-j)!\ge2^{k-1}N^{\underline j}\). But \(Z<2\) gives \(m^{\underline k}<4\cdot2^{v_2(k!)-v_2((j+2)!)}N^{\underline j}\le2^{k-1}N^{\underline j}\). In the other branch \(j\ge k\). If \(N\ge2m\), the reversed comparison gives \(N^{\underline j}\ge2^{j-1}m^{\underline k}\), also when \(j=k\). This contradicts \(Z>1/2\), as \(v_2((j+2)!)\le j+1\) and \(v_2(k!)\ge2\).

### Effective fixed-pair height and fixed-mover finiteness

For odd \(n\le999\), an unbounded cell would have odd \(m\le2001\); for odd \(m\le1001\) it would have odd \(n\le1999\). The [complete all-height census through 2001](../leading-term/Cardinality2001.md) already excludes every pair inside this range. The other pairs have no unbounded cell. Consequently a bound for all exponents of any actual collision at the fixed pair is
\[
 (m+n)^{\lceil(m+n)/2\rceil}(2^m+2^n-1)
 \left\lceil\log_2\left(\sum_{i=0}^m\binom mi i!+
          \sum_{i=0}^n\binom ni(3)_i\right)\right\rceil
\]
by the [bounded-cluster argument](RecessionCardinality.md). This extends [the previous exceptional bound of 121](SharedPrefix121.md). It leaves open isolated solutions at the pairs outside the direct census and makes no uniform-in-\(m\) height assertion for fixed small \(n\).

Fix \(j\) alone. The common degree support gives \(k\le2^j-1\). If \(k>j\), combine \(Z<2\) with \(N<2m\) and \(m^{\underline k}\ge(m/k)^k\) to get
\[
 m^{k-j}<4\cdot2^{v_2(k!)+j}k^k .
\]
If \(k<j\), the reversed comparison gives \(N^{j-k}<2^{v_2((j+2)!)+k}j^j\). The linear strip bounds the other full order in either case.

Finally let \(k=j\). The endpoint rule gives \(k+1=2^r\), and the [lower bound on positive counts](FiveImpossible.md) ensures \(r\ge3\). If \(m,N\) tended to infinity with these fixed counts, all four normalized corrections defining \(Z\) would tend uniformly to 1. Hence \(m/N\longrightarrow\alpha=2^{(1-r)/k}\), irrational since \(0<r-1<k\). Also \(|m/N-\rho|<3/N\). But \(\rho\) belongs to the compact set of ratios of sums of at most \(k\) distinct dyadic reciprocals normalized to contain 1 on each side. This set has only rational elements: in any convergent subsequence of each ordered list, an exponent either stabilizes or diverges, in which case its contribution tends to zero.

This separation is effective. At precision \(H\) enumerate normalized numerator and denominator masks on offsets \(0,\ldots,H\), with at most \(k\) marks. Enlarge each sum upward by \(2^{-H}\) for the entire remaining tail. These rational outer intervals for the ratio converge uniformly to the compact set. Separately, for \(U\le\min(m,N)\), \(U>2k+2\), put \(g=(1-2/U)(1-(k-1)/U)^k\). The inequalities \(1\le Q_p\le p/(p-1)\) and \((1-(k-1)/U)^k\le m^{\underline k}/m^k,N^{\underline k}/N^k\le1\) place \(\rho\) in \([\alpha g^{1/k}-3/U,\alpha g^{-1/k}+3/U]\). Increase \(H,U\) until the two enclosures are disjoint, testing algebraic endpoints with rational arithmetic. Termination follows from compactness and irrationality. The linear strip then bounds both total orders. Enumerating their finitely many [rank-one cluster cells](RankOneCap.md) gives an effective finite list of possible primitive arithmetic rays for this \(j\), up to tail and subprogression. The procedure does not bound the offsets along a surviving ray.

These statements apply to the two residuals of W403's accepted reduction of @kamijyojapan's adjacent-support target, with the moment and triple precedents of @RoaringRagnar, @YizhiJiao and @jknollm. The all-cardinality root remains open. [Exact auxiliary arithmetic replay](verify-linear-strip.cjs) · [Results](linear-strip-check.json)
