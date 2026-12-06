# Dyadic separation of the reciprocal-weight discrepancy at a terminal-order gap of two

For odd positive support cardinalities \(c=|S|\) and \(n=|T|\), assume \(|c-n-2|=2\). Set \(p=\min(c,n+2)\). Use \(D\) for the sum of the reciprocal weights \(2^{-i}\) on the side of terminal order \(p\), minus that sum on the side of terminal order \(p+2\). Both supports use positive integer exponents. If the factorial moments \(W_1(S)\) and \(W_3(T)\) are equal, then
\[
            p\,\operatorname{dist}\bigl(D,\,2^{-2048}\mathbb Z\bigr)>3 .
\]
In particular, both quadratic-gap families \(c=n\) and \(c=n+4\) admit **no collision for \(p\le6\cdot2^{2048}\)**, with unbounded input exponents and any pattern of overlap. The order bound follows because every real number lies within \(2^{-2049}\) of this lattice. For larger orders, the theorem controls the whole reciprocal sum, including cancellation between arbitrarily many positive and negative differences. It also applies at every coarser dyadic precision. Adjacency is unnecessary. The registered statement for unrestricted terminal orders remains open.

Here are two consequences for the support pattern. At a collision, the signed indicator of the two supports must take at least two distinct values at exponents strictly between 2048 and \(\lceil\log_2p\rceil\). If this indicator were constant there, complete the constant sequence through all higher exponents. Its reciprocal sum would be a multiple of \(2^{-2048}\). The error is at most \(2^{2-\lceil\log_2p\rceil}\); the exact order formula below makes the error times \(p\) strictly smaller than \(2\sqrt 2<3\). In particular, there must be at least one membership disagreement in that interval.

## Analytic reduction

For \(p\le2^{1001}\) the earlier complete gap-two census suffices. Otherwise set \(q=p+2,\ P=(p+1)q\). The leading-products identity and floor theorem give \(K A_p=P A_q\) for \(K=2^J,\ J=2m+1,\ p=\lfloor 2^m\sqrt2\rfloor-1\), where \(m=\lfloor\log_2p\rfloor\). All possible \(p\) are odd, and \(J\ge2003\). The normalized moment \(A_v\) is the actual moment divided by its highest-degree monomial. [Floor theorem](../mask-distribution/SparseCardinalities.md) · [Earlier complete range](../sparse-cardinalities/quadratic-complete.json)

Write \(r,s\) for the two reciprocal sums, so \(D=r-s\). For the side of terminal order \(v\), the normalized correction of degree \(j\) is \(e_j/[v(v-1)\cdots(v-j+1)]\), with \(e_j\) elementary symmetric in the reciprocals. Successive terms have ratio at most \(1/v\). The common least weight \(M\) gives \(s<2/M\le2r,\ r,s<1,\ |D|\le1/2\). Put \(u=A_p-1-r/p,\ w=A_q-1-s/q\). Then \(0\le u\le1/[p(p-1)],\ 0\le w\le1/[q(q-1)]\), and \(Pw\le s^2/2+1/q\) by isolating degree two. The earlier paper gives the ratio and remainder arguments in detail. [Normalized moments and signed identity](EffectiveQuadraticGap.md)

For \(E=K-P+pD\), the exact identity is
\[
        E A_p=s-(3+2/p)r+P(w-u)+D(r+pu).
\]
With \(p\ge100\) this gives \(|E|<19/4\): the three term magnitudes are bounded by \(3+2/p,\ 11/10,\ (1+1/(p-1))/2\). Also \(E<2/(p-1)\), since \(s-3r+s^2/2+\max(D,0)r\le0\), using \(s\le 2r\) when \(D\le0\), and \(s\le r\) when \(D>0\).

At any precision \(h\ge0\), take \(d=a/2^h\) to be a nearest dyadic to \(D\). At \(h=0\) a tie can be resolved toward zero. Then \(|d|\le1/2\). With \(X=(2p+3)2^h-a\), the nonzero integer \(L=X^2-2^{J+2h+2}\) satisfies
\[
           L/(4\cdot4^h)=p(D-d)+(3-d)^2/4-2-E .
\]
The exponent in the power of two is odd, and the middle expression \((3-d)^2/4-2\) is between \(-7/16\) and \(17/16\). If \(p|D-d|\le3\), it follows that
\[
                 -14\cdot4^h < L <36\cdot4^h .
\]
Beukers's Corollary 1 states \(N<435+10\log_2|L|\) for an integral solution \(X^2-L=2^N\) with \(L\ne0\). Since \(36^{10}<2^{52}\), this forces \(J<485+18h\). Applying the same corollary without assuming \(p|D-d|\le3\) yields the independent all-precision inequality
\[
 p\,\operatorname{dist}(D,2^{-h}\mathbb Z)
    >2^{(J-18h-453)/10}-93/16 .
\]
The additive constant is \(17/16+19/4\). [F. Beukers, *On the generalized Ramanujan–Nagell equation I*, §3, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf)

## Exact finite proof at precision 2048

For each odd \(2003\le J<37349\), compute \(p\) using the integer square root of \(2^J\) and discard the even orders. There are 17,673 exponents and 8,800 odd orders. The integer \(X\) is confined to an interval of radius \(2^{h-1}\) centered at \((2p+3)2^h\). For convenience the implemented screen enlarges that radius by one. It tests whether any admissible integer has a square strictly between \(2^{J+2h+2}-14\cdot4^h\) and \(2^{J+2h+2}+36\cdot4^h\). Two independent algorithms give the same **242** surviving exponents. One uses Newton's integer square root and the two closest integers in the interval. The other uses a restoring binary square root and finds the first integer square above the strict lower endpoint by bisection.

The remaining finite tests do not assume any restriction on the signed word. For each surviving exponent, the canonical modulo-three rule removes inadmissible orientations. Set \(P=(p+1)(p+2)\). Every possible minimum exponent \(R\) satisfies \(p\,2^R|P-K|<2\max(P,K)\), by the normalized-moment leading bound. For each remaining orientation and minimum, the pinned W403 interval-and-residue programs exhaust all possible support extensions. A tail bound on the normalized moment can discard an entire prefix. At the least unsettled bit, the odd singleton coefficient determines whether both supports take a mark or exactly one does. The final block algorithm tests every exceptional bit word and computes its unique compatible ordinary word; it leaves capped paths open. All finite bounds in this run serve as stopping limits for these exact infinite-height checks. [Proofs of the three verifiers](../sparse-cardinalities/DeepQuadratic.md) · [Original small-order argument](../sparse-cardinalities/SparseCensus.md)

The first pass checked 968 oriented minimum-weight roots in 81,640 prefix visits. The second pass checked its 36 unsettled roots in 224,814 visits. Thirteen reached the six-bit block pass, which used 66,716 visits. The sole remaining root had \(m=1449\), short exceptional orientation and \(R=3\). Its deeper replay closed in 16,520 visits with largest exponent 1753. Every remaining frontier is empty. Coarse time or depth limits do not count as a proof of emptiness.

The replay checks the SHA-256 of each reused source before loading its verification functions. It verifies both square-root postconditions, compares the two complete lists of post-screen survivors, and refuses to finish if any prefix is unresolved or equal. The ledger publishes the orientation, minimum, visits and depth of each directed row. The proof uses the mathematical bounds above together with exact integer computations. [Standalone replay](verify-reciprocal-gap.cjs) · [Full ledger](reciprocal-gap-ledger.json)
