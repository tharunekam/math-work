# A tail estimate conditioned on a shrinking window

Suppose \(x\in(0,1)\) has finite upper symmetric density for the limiting measure \(\mu\): \(\mu([x-u,x+u])\le Du\) for all sufficiently small \(u>0\). Write \(X=\prod_p(1-1/p)^{B_p}\) for its independent-prime representation, \(R_P=\prod_{p\le P}(1-1/p)^{B_p}\), \(U_P=\sum_{p>P}B_p/p\), and \(A_h=\{|X-x|\le h\}\). Then \(0\le R_P-X\le U_P\).

Suppose \(h\downarrow0\) and \(\sqrt{1/h}=o(P)\), with \(P\le1/h\). There is a constant depending only on \(x,D\) such that
\[
\mathbb E[{\bf1}_{A_h}U_P]
\ \ll_{x,D}\ \frac{h}{P\log(hP^2)}+\frac{h^2}{\log(1/h)}. \tag{1}
\]
In particular, for any fixed \(\varepsilon>0\),
\[
\Pr(A_h,\ R_P-X>\varepsilon/P)=o(h). \tag{2}
\]
The conclusion concerns the full law, with all possible patterns below \(P\) summed.

For each prime \(p>P\), independently condition on the other bits and replace the selected value by its unselected value. This gives the identity
\[
\mathbb E[{\bf1}_{A_h}B_p/p]
=\frac1{p(p-1)}\mathbb E[(1-B_p){\bf1}_{\{|X(1-1/p)-x|\le h\}}].
\]
Consider one dyadic block \(Q<p\le2Q\), \(P\le Q<1/h\). For a fixed \(v=X\), any eligible prime has \(v\ge x-h\ge x/2\) and \(|v-x|\le h+1/Q\le 2/Q\). The map \(s\mapsto v(1-1/s)\) on \([Q,2Q]\) has derivative at least \(x/(8Q^2)\). Thus eligible primes are restricted to a single interval of length at most \(16hQ^2/x\). The Brun–Titchmarsh upper bound for an interval of length \(L\) is \(O(L/\log L)\) uniformly in its location for \(L\) sufficiently large. Enlarge small eligible intervals up to \(L=16hQ^2/x\) before applying this estimate. Here \(hQ^2\ge hP^2\to\infty\). At each eligible \(v\), summing the weights \(1/(p(p-1))\) over the block therefore costs \(O_x(h/\log(hQ^2))\). Integration over \(\{|v-x|\le2/Q\}\) costs a further \(O_D(1/Q)\), yielding \(O_{x,D}(h/(Q\log(hQ^2)))\). The sum over these dyadic blocks is bounded by the first term in (1).

For all \(p>1/h\) the event on the right implies \(|X-x|\le2h\). Use \(\mu([x-2h,x+2h])\ll_D h\) and \(\sum_{p>1/h}1/(p(p-1))\ll h/\log(1/h)\), the latter by dyadic summation of the elementary prime-counting upper bound. Truncate the final dyadic block of the preceding sum at \(1/h\) to keep the partition disjoint. Tonelli proves (1). Markov and \(P\le1/h\) give (2).

**Consequence for reaching a rational centre.** Suppose in addition that \(F'(x)=d>0\), so \(\Pr(A_h)=2dh+o(h)\), and that \(Ph\to0\). Then \(P|R_P-x|\to0\) in probability under the laws conditioned on \(A_h\). For \(x=a/b\) nonattained and \(M_P=\prod_{p\le P}p^{B_p}\), the integer gap gives \(|R_P-x|\ge1/(bM_P)\). It follows that \(M_P/P\to\infty\) in these conditional laws. For arbitrary nonattained \(x\) having a finite positive derivative, the moving-cylinder lower bound gives instead \(M_P\log(2M_P)/P\to\infty\) in conditional probability. To check this conclusion, first \(M_P\to\infty\) in conditional probability since \(R_P\to x\) and every bounded collection of patterns has positive distance from \(x\); then \(|R_P-x|M_P\log M_P\to\infty\) in conditional probability. Divide by \(P|R_P-x|\to0\). These conclusions hold simultaneously for each fixed finite list of allowed cutoffs by the union bound.

**Limits.** If \(hP^2\) stays bounded, the prime intervals after deletion can have bounded length, and no uniform sieve gain follows. For \(\sqrt{1/h}=o(P)\ll 1/h\), (2) constrains the offset on scale \(1/P\), which can still exceed the target width \(h\). It does not establish that every component with offset much less than \(1/P\) contributes \(o(h)\). Erdős's 1939 global singularity proof selects a positive proportion of small smooth components by harmonic averaging. Here a candidate positive tangent at a nonattained rational forces the corresponding local proportion of small components to vanish. The two proportions use different conditioning and yield no contradiction.

[Montgomery and Vaughan, *The large sieve* (1973)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [Erdős, original global singularity proof, §3](https://www.renyi.hu/~p_erdos/1939-11.pdf)

## Several marked primes at a fixed centre

Fix \(1/2<\alpha<\beta\le1\), put \(Z=1/h\), and write \(N=\sum_{Z^\alpha<p\le Z^\beta}B_p\). For a point of positive finite derivative and every fixed \(s>0\),
\[
\sup_{h\ {\rm sufficiently\ small}}\mathbb E[e^{sN}\mid A_h]<\infty. \tag{3}
\]
Here \(\alpha,\beta,s,x,D\) are fixed; uniformity as \(\alpha\downarrow1/2\) is not asserted.

Write \(L_h=\sum_{Z^\alpha<p\le Z^\beta}(p-1)^{-1}\), which stays bounded by Mertens' theorem. For \(k\ge1\) expand \(\binom Nk\) over increasing \(k\)-tuples of primes. Delete every prime in a tuple using the independent-bit identity. Its new weight is the product of the insertion odds \(\prod_{i=1}^k(p_i-1)^{-1}\), and the indicator requires \(|X\prod_{i=1}^k(1-1/p_i)-x|\le h\). Dropping factors \(1-B_{p_i}\) gives an upper bound.

Group tuples by \(Q<p_1\le2Q\) and sum the smallest marked prime first with all other primes and \(v=X\) fixed. Whenever a mark is eligible its prefactor \(v\prod_{i=2}^k(1-1/p_i)\) is at least \(x-h\ge x/2\). As in (1), the total sum of the \(p_1\)-odds is \(O_x(hQ/\log(hQ^2))\). Every eligible original tuple also has \(|v-x|\le h+\sum_i1/p_i\le(k+1)/Q\). Enforce that restriction before enlarging the prime summations. The \(\mu\)-mass of this symmetric interval is \(O_D((k+1)/Q)\) for all \(k\): enlarge the original density constant to cover all radii by the total-mass bound \(1\). Thus the contribution of this block is at most
\[
C_{x,D}h\,\frac{k+1}{\log(hQ^2)}\,
            \frac{L_h^{k-1}}{(k-1)!}.
\]
The last factor sums over the remaining \(k-1\) distinct increasing primes, and is still valid on discarding their dependence on \(p_1\). The dyadic block sum of \(1/\log(hQ^2)\) is \(O_{\alpha,\beta}(1)\): there are \(O(\log Z)\) blocks and each denominator is at least \((2\alpha-1)\log Z\). This proves the same bound for \(\mathbb E[\binom Nk{\bf1}_{A_h}]\) after omitting the logarithmic denominator and changing the fixed constant. Expand \(e^{sN}=(1+(e^s-1))^N\). Summing the displayed factorial bounds converges uniformly for fixed \(s\) since \(L_h=O_{\alpha,\beta}(1)\). Division by \(\Pr(A_h)\sim2F'(x)h\) proves (3).

For a nonattained interior point with such a derivative, (1) at \(P=Z\) shows \(|R_Z-x|\le 2h\) with conditional probability tending to one. The deterministic prime-count bound for \(R_Z\) and (3) for \(\beta=1\) now imply that, for each \(\varepsilon>0\),
\[
\Pr\!\left(\sum_{p\le Z^\alpha}B_p\ge
(1/\log 2-\varepsilon)\log\log Z\;\middle|\;A_h\right)\longrightarrow1.
\]
This places the excess prime factors below every fixed \(Z^\alpha\) with \(\alpha>1/2\). It does not justify iterating at \(\alpha<1/2\): the hypotheses are conditional on this one window \(A_h\), and replacing it by a larger window changes the conditional measure.
