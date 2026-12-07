# Review of the real-weighted coefficient bounds

The four fractional divisibility bounds hold for an exact denominator-three plateau identity with integral polynomials \(P,S\). Let \(d=\deg P>0\), \(a=[X^d]P\), \(0\le\delta\le2\), and
\[
 H_\delta=\frac1d\min\{v_2(a),\,v_5(a)+(1+\delta)/2\}.
\]
Then
\[
 \begin{array}{ll}
 v_2(P_i)\ge iH_\delta,& v_5(P_i)\ge iH_\delta-(1+\delta)/2,\\
 v_2(S_i)\ge iH_\delta-1/2,& v_5(S_i)\ge iH_\delta-1-\delta/2.
 \end{array}
\]
An identically zero coefficient satisfies any of these finite lower bounds. The theorem restricts coefficients of a hypothetical family. The original A087597 infinitude question remains open.

## Valuations of the decimal words

The signed and unsigned word polynomials include the terminal group and satisfy
\[
 E=-a_0-P(P+3)/2+(a^2/2)X^{2d},\qquad B=5S(S+1).
\]
The final correction cancels the artificial degree-\(2d\) term in \(E\), matching the absence of that term from \(B\) in the strict plateau. The constant correction is the units digit of the input. The signed and unsigned groups vanish together. For any nonzero pair, its minimum among the valuations at two and five is the common number \(t\) of trailing decimal zeros. After removing \(10^t\), the two words agree up to sign modulo 20.

* If \(v_2(E_i)=t<v_5(E_i)\), both shortened words are odd multiples of five. Two is the unique minimizing prime even after adding \(\delta\) to the five-adic valuation.
* If both valuations equal \(t\), both shortened words are prime to ten. Both valuations agree exactly in each pair, including their tie at \(\delta=0\).
* If \(v_5(E_i)=t<v_2(E_i)\), both shortened words are even units at five. Reduction modulo four gives either an exact two-adic valuation \(t+1\) for both, or two valuations each at least \(t+2\). The first alternative transfers every comparison, including the tie at \(\delta=1\). In the second alternative \(t+\delta<t+2\) ensures that five alone minimizes.

Thus for \(0\le\delta<2\) the minimum of \((v_2,v_5+\delta)\) and the full set of attaining primes agree for \(E_i,B_i\). A tie at the endpoint two genuinely need not transfer. For example the digit path \(2,4,3\), in low-to-high order, gives \(E_i=2-10=-8\), \(B_i=2+10=12\). At \(\delta=2\) the sets are \(\{5\}\) and \(\{2,5\}\). The proof obtains its endpoint bounds by continuity.

## The weighted products and their corrections

Put \(w_p(F)=\min_i(v_p(F_i)-ih)\) and \(w_p(0)=+\infty\). Subtracting \(ih\) at a fixed index from both prime valuations preserves their adjusted minimum and attaining set. The global minimum over \(i,p\) is therefore the same for \(E,B\). The union of the coefficientwise sets at the globally minimizing indices proves equality of the global attaining-prime sets. No common minimizing index for different primes is required.

Fix irrational \(0<h<H_\delta\), assuming \(H_\delta>0\). Distinct nonzero coefficients of a rational polynomial cannot have equal \(p\)-weights because their ordinary valuations are integers and their unequal indices have irrational weight difference. Each nonzero factor of a product consequently has a unique minimizing term. Their product has strictly smaller weight than every other product term. At its own degree the other terms then have strictly greater ordinary valuation, so the coefficient cannot cancel. This proves multiplicativity in the form \(w_p(FG)=w_p(F)+w_p(G)\). Addition has the usual minimum inequality, strict separation giving equality.

The adjusted weights of both corrections in \(E\) are at least \(-1\). This is immediate for \(-a_0\), including \(a_0=0\). For the leading correction the two expressions are
\[
 2v_2(a)-1-2dh,\qquad 2v_5(a)-2dh+\delta.
\]
Both satisfy the bound by the definition of \(H_\delta\). In particular the leading cancellation in the polynomial itself poses no exception: if the weight of its product term at an attaining prime were below \(-1\), that correction could not cancel a term of such low weight.

Write \(\alpha_p=w_p(P),\ \beta_p=w_p(S)\). Suppose the common adjusted minimum for \(E,B\) is less than \(-1\), and fix the same attaining prime \(p\). Then \(\alpha_p<0\). Otherwise \(P\) and \(P+3\) both have nonnegative weight there, making a product below the threshold impossible. Similarly \(\beta_p<0\). Adding the constants three or one preserves these negative weights, so comparison of the two product terms gives
\[
 2\alpha_p-v_p(2)=2\beta_p+v_p(5).
\]
The common offset \(\delta_p\) cancels. Writing the two unique minimizing weights as \(A-ih,C-kh\), the equation is \(2(A-C-(i-k)h)=1\) for **either** prime because \(v_p(2)+v_p(5)=1\). For \(i=k\) the left side is even, and for unequal indices it is irrational. Thus the common minimum is at least \(-1\). If \(E=B=0\), no finite minimum below \(-1\) exists in the first place. If \(S=0\) or \(-1\), its product vanishes and no negative \(\beta_p\) can occur.

Were \(\alpha_2<0\) or \(\alpha_5<-(1+\delta)/2\), its product would dominate the corrections and give an adjusted weight below \(-1\). Likewise \(\beta_2<-1/2\) or \(\beta_5<-1-\delta/2\) makes the adjusted weight of \(5S(S+1)\) too small. These four statements give the desired coefficient bounds with \(h\) in place of \(H_\delta\). Irrational \(h\) can tend to \(H_\delta\) from below. The case \(H_\delta=0\) follows from the given integrality. Finally \(H_\delta\) is continuous in \(\delta\), so the four inequalities extend to \(\delta=2\) without any tie assertion there.

For nonzero coefficients one has \(i\le d\) for \(P\), and \(i<d\) for \(S\) because the value degree is strictly below \(2d\). Thus the two-adic bounds are strongest at \(\delta=2\), while the five-adic bounds are strongest at \(\delta=0\) because the rate of increase of \(iH_\delta\) is at most \(i/(2d)\le1/2\). Integer valuations allow rounding each individual bound upward. These are primewise necessary divisibilities, with no existence conclusion. This review used no Lean or official checker.

| Reviewed source | SHA-256 |
|---|---|
| [Weighted normalization theorem](../fresh-positive/real-weighted-normalization.md) | 7dc4a5c28fb815c83a98161d0febbba029819a9dc35308049dfd3810c4aad641 |
| [Integral normalization and endpoint terms](decimal-scale-normalization-review.md) | 3cf6730cae6e15b33a67cf850d89e01afbcd6ac6e56bad4877000106b79b6527 |
| [Signed-digit congruence modulo 20](quintic-complete-review.md) | 7e02aaf44e8e0d457001f365a1431d6cf487906444602e4ce06b95b694b5e9e9 |
