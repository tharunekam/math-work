# Independent review of the binary progression injection

**PASS for the supplied universal mathematical construction. No numerical scan or compiler claim.** The complete general-width note still needs its own frozen-source review.

Let $M\ge3$ be fixed and odd, let $T=\operatorname{ord}_M(2)$, and put $\Delta=M-1$. Necessarily $T\ge2$. In

\[
b_j=\sum_{i<j}2^{Ti+1}+\sum_{j\le i<\Delta}2^{Ti},\qquad0\le j\le\Delta,
\]

the occupied positions lie in disjoint two-position blocks. Each representative therefore has exactly $\Delta$ one-digits, so $V_2(b_j)=\Delta$. Its residue is $\Delta+j\pmod M$, giving every residue exactly once, and $b_j<2^{T\Delta}$.

For $n=2^e q<2^d$ with $q$ odd and $V_2(q)=e\ge E$, choose $j$ so that

\[
n'=2^\Delta n+2^{d+\Delta}b_j
\]

has the prescribed residue modulo $M$. This is possible because the coefficient $2^{d+\Delta}$ is invertible. With $t=d-e\ge1$, the new odd quotient is $q'=q+2^t b_j$. The two binary blocks do not overlap, so $V_2(q')=e+\Delta=v_2(n')$; the lower threshold $E$ is preserved.

The original endpoint is recovered by

\[
(n'/2^\Delta)\bmod2^d=n.
\]

Thus the map is injective at each fixed ambient height. Using the integer inequality $b_j\le2^{T\Delta}-1$ gives the strict bound

\[
n'<2^{d+(T+1)\Delta}.
\]

The digit penalty is fixed with $M$, which preserves the family's asymptotic exponent in any fixed residue class. It supplies neither equidistribution nor a lower constant uniform in a growing modulus. For $M=1$, use the identity map.

The general odd-prime construction also needs a zero lowest digit in the added high block to handle $p=3$. The parent confirmed the representatives are multiplied by $p$, so their boundary correction is zero and their residues still cover the coprime modulus.

The formal ledger remains **19 selected statements and 38 clean reports**. This review adds an ordinary proof check only and makes no all-prime governor or R4-endpoint claim.
