# Determining stationary supports from the two terminal equations

For a positive affine ray in @kamijyojapan's registered problem, the [moving-order band](MovingOrderBand.md) gives \(K=2^A<Q<2K\), with \(Q\) even. Write \(s=\nu_2(Q)<A,\ g=Q-K\), and \(F=\operatorname{oddpart}((Q-1)!/(K-1)!)\). The ordinary and exceptional stationary supports \(C,B\), called \(D,E\) on the smaller- and larger-terminal sides respectively, obey
\[
 W_1(C)=W_3(B),\qquad W_K(D)=F W_Q(E).
\]
If \(F\not\equiv1\bmod 2^{s+1}\), the second equation already fails. Otherwise the two equations uniquely determine the stationary binary masks at every precision. Adding a mark at \(e\) changes \(W_d\) by \(d\,2^eW_{d+1}\), of exact valuation \(e+\nu_2(d)\). At each new bit \(e\) the top equation modulo \(2^{s+e+1}\) determines the larger-terminal bit first; the constant equation modulo \(2^{e+1}\) then determines the other. A higher mark has no effect.

**For each proposed stationary orientation one can decide whether the two equations have an admissible pair of finite supports.** This does not establish a ray when a pair passes. For \(d=|k-j|>0,\ q=\min(k,j)\), the previous [paired factorial inequality](MovingOrderBand.md) bounds \(|E|\) by the greatest integer \(Z\ge0\) for which the appropriate line holds:
\[
  (j+Z+2)^{\underline d}<2^{k+\nu_2((j+2)!)-\nu_2(k!)}\quad
       \text{if the smaller terminal is ordinary},
\]
\[
  (k+Z)^{\underline d}<2^{j+2+\nu_2(k!)-\nu_2((j+2)!)}\quad
       \text{if it is exceptional}.
\]
If the first candidate zero is already outside the bound, the case fails. Since respectively \(c\le 2b+5\) or \(b\le2c-1\), both sets together have at most \(L=3Z+5\) marks. When \(d=0\), the [effective equal-mover bound](LinearCardinalityStrip.md) gives such a total cap instead.

At any prefix write \(U=W_1(C)-W_3(B)\), \(V=W_K(D)-F W_Q(E)\). If both ordinary integer residuals vanish all subsequent bits are zero by uniqueness. Otherwise the next occupied exponent is \(\min(\nu_2(U),\nu_2(V)-s)\) with zero residuals omitted. This iteration halts either at a finite candidate or on exceeding the proved finite caps. For actual stationary supports one can bound all occupied exponents by \(2^L H_0\), where \(H_0=L+L\lceil\log_2(Q+L)\rceil+Q\lceil\log_2 Q\rceil+2\). In fact at any prefix let \(T\) be the larger of the two exponent sums. The at most \(2^L\) subset terms have weights at most \(2^T\), factorial multipliers at most \((Q+L)^L\), and \(F\le Q^Q\). A nonzero residual has absolute value at most \(2^{T+H_0}\). Therefore the next exponent \(e\le T+H_0\), and the larger exponent sum grows to at most \(2T+H_0\) at each of at most \(L\) steps.

## An explicit cap when the moving counts are equal

For \(k=j=K-1\), let \(\alpha=2^{(1-A)/k}\), irrational since \(0<A-1<k\). In [the reciprocal comparison](LinearCardinalityStrip.md) the minimum-class ratio \(\rho\) is a quotient of sums in \([1,2)\). Each has at most \(k\) distinct dyadic terms in negative powers of two, including its leading one. Set \(h=A+2k+\lceil\log_2 k\rceil+10,\ H_0=0,\ H_{i+1}=kH_i+h\). There are at most \(2k-2\) nonleading terms, so one of the \(2k-1\) disjoint exponent annuli \((H_i,H_{i+1}]\) is empty in both sums. At that \(H_i\) let \(u,v\) be their truncated values. The nonzero \(2^{A-1}u^k-v^k\) has absolute value at least \(2^{-kH_i}\) by clearing denominators. As \(u,v\) and \(u/v\) are at most two, the factorization of the difference of powers gives
\[
 |u/v-\alpha|\ge2^{-kH_i-A-2k}/k .
\]
The two omitted tails change the ratio by at most \(3\,2^{-H_{i+1}}\), less than half the lower bound. Hence \(|\rho-\alpha|\ge\delta=2^{-kH_{2k-2}-A-2k-1}/k\) uniformly in all exponents.

For \(U=\min(M,N)>2k+2\), the earlier comparison bounds \(\rho\) between \(\alpha G^{1/k}-3/U\) and \(\alpha G^{-1/k}+3/U\), with \(G=(1-2/U)(1-(k-1)/U)^k\). Here \(G^{1/k}>1-(k+1)/U\), so \(G^{-1/k}<1+2(k+1)/U\). Thus \(U\le(2k+5)/\delta\); the smaller-\(U\) alternative also satisfies this bound. The full-cardinality strip bounds both \(M,N\) by \(2U\), so \(L=4(2k+5)/\delta\) is an explicit total stationary cap. This supplies the same terminating decision in the equal-mover case without a compact-set search.

## Computed exclusions at all velocities

Extending a fixed prefix of \(H\) bits to \(2H\) bits yields a two-by-two linear system modulo \(2^H\) in the two new binary words. All products with at least two new marked weights vanish modulo \(2^{2H}\) in the constant equation and modulo \(2^{2H+s}\) in the top equation. The constant row has odd coefficients \(W_2(C),-3W_4(B)\). After dividing the top row by \(2^s\), the smaller-terminal coefficient is even and the larger-terminal coefficient is odd. The determinant is odd, so every block is uniquely determined.

| Smaller order | Gap | Smaller side | Capped side | Cap | Exponent of first excess |
|---:|---:|:---|:---|---:|---:|
|256|20|exceptional|ordinary|6,306|12,466|
|256|22|exceptional|ordinary|3,080|6,175|
|512|46|exceptional|ordinary|2,764|5,628|
|512|54|ordinary|exceptional|1,428|2,823|
|512|54|exceptional|ordinary|607|1,241|

The [exact arithmetic verifier](verify-fixed-base-decision.cjs) advances the two equations over each block using the integer Newton power-sum recurrence for \(j!e_j\). To check the final certificates independently, it also computes the elementary symmetric coefficients by multiplying \(\prod_e(1+2^eY)\) in a balanced tree; the two terminal congruences, the cardinality cap and the first excess must all agree. The [raw word certificates](fixed-base-inverse-check.json) include cleared as well as occupied bits. The separate Python bit-by-bit insertion and blockwise implementation matched the first excess and both mask hashes on the 6,175-bit case. Combining these all-velocity exclusions with [the smaller-order table](MovingOrderBand.md), every potential registered ray with \(K\le256\) now has gap two and at least six distinct velocities at most \(76\) times the least velocity. The order \(K=16\) fails altogether. Other orders and isolated configurations remain open.
