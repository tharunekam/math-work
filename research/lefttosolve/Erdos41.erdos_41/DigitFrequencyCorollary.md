# Word frequencies in the individual elements of a B₃ set

Fix a base \(b\ge2\), a word \(w\) of length \(s\ge1\) over its digit alphabet, and a tolerance \(0<\delta\le1\). Use the usual base-\(b\) expansion without leading zeros. If a positive integer \(a\) has \(L\ge s\) digits, let \(f_w(a)\) be the number of occurrences of \(w\), including overlaps, divided by \(L-s+1\). There are constants \(C,\kappa>0\) depending only on \(b,s,\delta\) such that every B₃ set \(A\) and every \(X\ge1\) satisfy
\[
 \#\{a\in A\cap[1,X]:L(a)\ge s,\ |f_w(a)-b^{-s}|\ge\delta\}
 \le C X^{1/3-\kappa}.
\]

For a fixed length \(L\ge2s\), separate the exceptional elements into those whose frequency is too high and those whose frequency is too low. Let \(P\) be either of the two nonempty sets. Number the \(M=L-s+1\) possible block positions from the least-significant end, and let \(p_j\) be the fraction of elements of \(P\) showing \(w\) at position \(j\), in the usual printed order. The average of the \(p_j\) equals the average of \(f_w(a)\) over \(P\). With the sign fixed, its discrepancy from \(b^{-s}\) is at least \(\delta\). Therefore at least \(\delta M/2\ge\delta L/4\) positions have discrepancy at least \(\delta/2\), since every signed discrepancy is at most one.

Apply the [finite bound for biased digit blocks](DissociatedSpectrum.md) to the B₃ set \(P\) with \(N=b^L\). Every position used satisfies \(b^{j+s}\le N\). If \(c=c_{b,s,\delta/2}\) is the exponential constant in that bound, then
\[
 |P|\ll_{b,s,\delta} b^{L/3}\exp(-c\delta L/4)
 \le C' b^{L(1/3-\kappa)},\qquad
 \kappa=\min\{1/6,c\delta/(4\log b)\}.
\]
Lengths below \(2s\) contribute a bounded number of integers. Summing the geometric progression through \(L=\lfloor\log_b X\rfloor+1\), with both signs included, proves the claim.

## Normality of a base-specific concatenation

Suppose \(a_1<a_2<\cdots\) are the positive elements of a B₃ set and its counting function satisfies \(A(X)\ge X^{1/3-o(1)}\) for all sufficiently large \(X\). For each base \(b\), form \(x_b\in[0,1]\) by concatenating the base-\(b\) expansions of those integers, in increasing order, after the radix point. Then \(x_b\) is normal in base \(b\). Each choice of \(b\) defines its own real number.

Indeed, the total digit length of terms up to \(X\) is of order \(A(X)\log X\). All but at most \(X^{1/8}\) of those terms exceed \(X^{1/8}\). Fix \(w,\delta\) as above. The exceptional terms contribute \(O_{b,s,\delta}(X^{1/3-\kappa}\log X)=o(A(X)\log X)\) digits. In all other terms of length at least \(s\), the frequency differs from \(b^{-s}\) by at most \(\delta\). Words crossing boundaries and the difference between a term's length and its number of internal start positions each affect at most \(O(s A(X))\) positions. Thus the limiting discrepancy at the ends of terms is at most \(\delta\), for every \(\delta>0\). Arbitrarily placed cutoffs give the same limit. For large \(X\), the growth hypothesis implies \(A(X)\ge X^{1/4}\), hence \(a_{n+1}\le(n+1)^4\) for large \(n\). Its digit length is \(O(\log n)\), while the preceding \(n\) terms have at least \(n\) digits altogether. This proves the required frequency limit for every word \(w\).
