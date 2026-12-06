# Sparse ordinary cardinalities at each fixed exceptional order

Fix \(n\ge1\). Count the integers \(m\le X\) for which **some** ordinary support \(S\) of size \(m\) and some exceptional support \(T\) of size \(n\) satisfy \(W_1(S)=W_3(T)\). With positive distinct exponents but otherwise unbounded marks and gaps, this count is
\[
 O_n\!\left(X^{2/3}(\log(2X))^{2(n-1)/3}\right).
\]
If \(n\ge2\) and \(T\) must contain an adjacent pair, the logarithmic power improves to \(2(n-2)/3\). Neither calculation assumes odd cardinalities. At the registered order five with adjacency the upper bound is \(O(X^{2/3}(\log(2X))^2)\), which addresses arbitrary ordinary cardinalities above the [finite certified sweep](FiveMarkOrders.md). The earlier [cardinality density result](../sparse-cardinalities/CardinalityDensity.md) bounded the number of smaller orders when the larger one was fixed. Here the exceptional order stays fixed while the ordinary order grows.

Take a dyadic block \(N\le m<2N\), for \(N\) large enough in terms of \(n\), and set \(H=\lceil\log_2 N\rceil\). The normalized correction \(A_m(S)\) to the full ordinary monomial lies between 1 and \(1/(1-1/m)\), since the reciprocal mass of distinct positive dyadic weights is less than 1. Consequently \(\log_2 A_m(S)=O(1/N)\) uniformly. For \(q=n+2\), discard the exceptional reciprocal marks above \(H\) in \(A_q(T)\), retaining just the prefix \(P=T\cap[1,H]\) in the elementary reciprocal formula with the **original** terminal order \(q\). Its future reciprocal mass is at most \(2^{-H}\). For a fixed known subset of size \(j\le n\), the multiplier from all future subsets is bounded by \(1/(1-2^{-H}/(q-j))\), because \(i!(q-j)_{\underline i}\ge(q-j)^i\) for every allowed extension. Therefore the change in the normalized logarithm is \(O_n(1/N)\), uniformly over all higher exponents.

At least one exceptional exponent is greater than \(H\). Otherwise the exceptional moment is less than \((n+2)!\,2^{nH}\), whereas the ordinary moment is at least \(2^{m(m+1)/2}\). There are \(O_n(H^{n-1})\) possible low prefixes \(P\). If an adjacent pair is required, this improves to \(O_n(H^{n-2})\): a pair entirely above \(H\) leaves at most \(n-2\) low positions; a wholly low pair removes one free position among at most \(n-1\); a straddling pair forces the low position \(H\). These statements include the possibility that multiple adjacent pairs occur.

Equality of the original moments implies that \(F(m)=\log_2(m!)\), modulo integers, lies within \(O_n(1/N)\) of one of \(K\) fixed real centers. The centers are determined by \(\log_2((n+2)!/2)+\log_2 A_q(P)\); the dyadic full products contribute integers. Here \(K=O_n((\log(2N))^{n-1})\), or the exponent is \(n-2\) with adjacency.

For a positive integer \(d\le N\), \(G_d(m)=F(m+d)-F(m)\) has one-step increment
\[
 G_d(m+1)-G_d(m)=\log_2(1+d/(m+1))\asymp d/N
\]
on the block, with absolute constants. It is increasing with total variation \(O(d)\). If \(m,m+d\) are both possible, \(G_d(m)\) is within \(O_n(1/N)\), modulo an integer, of one of \(K^2\) differences of centers. At each integer lift of one difference the narrow window contains \(O_n(1)\) integral starting indices, and only \(O(d)\) lifts meet the range. Thus this difference \(d\) accounts for \(O_n(K^2d)\) possible starts.

List all possible ordinary cardinalities in increasing order in the block. At most \(N/D\) consecutive gaps exceed \(D\). The total number of shorter consecutive gaps is \(O_n(K^2D^2)\) by summing the preceding bound, so the full count is \(1+O_n(N/D+K^2D^2)\). Choose \(D=\lfloor(N/K^2)^{1/3}\rfloor\), bounded below by 1 for sufficiently large \(N\). This gives \(O_n(N^{2/3}K^{2/3})\) per block. Summing over dyadic blocks proves both bounds. This density estimate permits individual exceptional cardinalities and does not decide the remaining registered H1.
