# A counterexample would require many large primes of exponent one

Write \(B_Q\) for the delayed deleted set, \(U_Q\) for its full cylinder union and \(L_X(A)=H_{\lfloor X\rfloor}^{-1}\sum_{n\le X,n\in A}1/n\). Suppose the unrestricted singleton problem has a counterexample. Then a subfamily of that counterexample still has no logarithmic density and, simultaneously for every \(\delta>0\), its moduli satisfy
\[
\#\{p\mid q:\ v_p(q)=1,\quad
p>\log(3q)\exp((\log\log(3q))^{1-\delta})\}\longrightarrow\infty.
\]
In particular, after removing any fixed number of largest prime factors, with multiplicity, the remaining cofactor divided by \((\log q)^K\) tends to infinity for every fixed \(K\). The reduction retains the original singleton residues.

## The larger threshold

Use the endpoint proof of [GrowingPrimeCutoff.md](GrowingPrimeCutoff.md) with \(b=\log\log X\), fixed \(0<\delta<1\), \(y=(\log X)\exp(b^{1-\delta})\), and \(z=(\log X)/b^{C_0}\). Partial summation and Chebyshev give
\(\sum_{z<p\le y}1/p=O_{\delta,C_0}(b^{-\delta})\).
For fixed rank \(R\) beyond \(y\), the contribution of \(y\)-smooth parts containing more than \(K\) distinct primes in \((z,y]\) is at most \(O_{\delta,R,K,C_0}(b^{R+1-\delta(K+1)})\) in total reciprocal mass after multiplying by the remaining rough-rank budget. Choose \(K\) with \(\delta(K+1)>R+1\) and then \(C_0>R+K+2\). The repeated prime powers beyond \(y\) are negligible by the same Euler product; the resulting low-rank family beyond \(z\) satisfies the same fiber estimate. Replacing \(X\) by \(3X\) inside the threshold throughout affects none of these bounds.

Consequently for each fixed \(R,\delta\) the subfamily having at most \(R\) prime divisors of exponent one above the stated threshold evaluated at its **own modulus** is internally approximable in upper natural density. Indeed the threshold is eventually increasing and \(q\le X\) only increases it at observation \(X\). Finitely many small exceptions have finite periodic approximants. Results for \(0<\delta<1\) imply the stated conclusions for larger \(\delta\) too by monotonicity for sufficiently large \(q\).

## Preserving an oscillation

Every finite subfamily has logarithmic density equal to its full union's Haar measure. Hence for the original union \(\liminf_X L_X(B_Q)\ge\beta=\mu(U_Q)\). If its logarithmic density fails to exist, write \(\limsup_X L_X(B_Q)=\beta+16\eta\) with \(\eta>0\). Choose a finite \(H_0\) of footprint greater than \(\beta-\eta\).

At stage \(k\), let \(S_k\) be the union, over \(1\le j\le k\), of the subfamilies with at most \(j\) exponent-one prime factors above the modulus threshold for \(\delta_j=1/(j+2)\). The finite union is internally approximable in upper natural density, hence also in upper logarithmic density. Maintain a finite selected family \(F\supseteq H_0\). Beyond the previous peak choose a recovery cutoff \(N\) with \(L_N(B_F)\le\beta+\eta\), using the finite periodic density. Pick finite \(G_k\subset S_k\) with \(\limsup_X L_X(B_{S_k}\setminus B_{G_k})<\eta\). Set \(E=F\cup G_k\cup\{q\in Q:q\le N\}\), a finite family.

At some arbitrarily large \(X>N\), all of the following hold:
\[
L_X(B_Q)>\beta+15\eta,\quad L_X(B_E)\le\beta+\eta,\quad
L_X(B_{S_k}\setminus B_{G_k})\le\eta,\quad L_X(B_{H_0})>\beta-2\eta .
\]
The last three hold eventually; the first occurs along the original peaks. At least \(13\eta\) mass through \(X\) lies outside \(B_E\cup B_{S_k}\) but inside \(B_Q\). Add to \(F\) the finitely many \(N<q\le X\) outside \(S_k\). They cover this mass, since an active witness must have \(q\le X\) and a witness at \(q\le N\) would have been in \(E\). It is disjoint from \(B_{H_0}\), so the selected family's mass at \(X\) is greater than \(\beta+11\eta\). Current and later additions all have modulus above \(N\) and cannot alter the recovery value. Continuing yields an oscillating subfamily.

Every modulus first added at stage \(k\) has more than \(k\) qualifying prime divisors for \(\delta_k\). For any fixed \(\delta>0\), all late stages use a threshold at least the \(\delta\)-threshold. Each stage adds finitely many moduli. This proves the stated limits. Deleting \(r\) largest factors leaves arbitrarily many factors larger than \(\log q\), proving the cofactor assertion. These are necessary properties for a reduced counterexample, not a contradiction: typical large integers can have many such prime divisors.

The deduction uses only results explicitly stated in [GrowingPrimeCutoff.md](GrowingPrimeCutoff.md) and elementary diagonal selection. Neither this reduction nor the full natural-density criterion is a machine-checked proof of the unrestricted root.
