# The pure leading denominator \(56{,}598{,}313\)

Let \(p=56{,}598{,}313\). If the reduced denominator of a positive rational leading limit \(\alpha\), after factors two and five are removed, is \(q=p^a\) for any \(a\ge1\), infinitely many triangular outputs with that limit cannot have ordinary adjacent-digit-difference preimages. This applies to fixed rational polynomial output indices with no restriction on their other coefficients. The result here concerns a **pure power** of \(p\). The general theorem for composite denominators has a different scope. [General Wieferich restriction](RATIONAL_OUTPUT_WIEFERICH_487.md)

The prime and multiplicative-order computations are exact. Trial division proves \(p\) prime, and
\[
 p-1=2^3\cdot3\cdot31\cdot127\cdot599 .
\]
For each prime factor \(l\) in this factorization, \(10^{(p-1)/l}\not\equiv1\bmod p\). Also \(10^{p-1}\equiv1\bmod p^2\) and \(10^{p-1}\not\equiv1\bmod p^3\). Thus the order of ten modulo both \(p\) and \(p^2\) is \(p-1\), and the Fermat valuation is two. If \(a\ge2\), the translated-grid formula of the previous theorem gives \(M=p^{2a-2}>250\), impossible by the 846–849 forbidden interval. It remains to handle \(a=1\). [Order-lifting and interval proof](RATIONAL_OUTPUT_WIEFERICH.md)

Write \(H=\langle10\rangle\) in the unit group modulo \(p^2\). Its reduction modulo \(p\) is bijective onto all nonzero residues. Hence every coset has exactly one representative \(1+pA\), \(0\le A<p\). Every \(k=1,\ldots,59\) gives \(h_k=k^p\bmod p^2\) in \(H\). Indeed \(h_k^{p-1}=1\bmod p^2\) by Euler's theorem and \(h_k\equiv k\bmod p\). There is at most one solution to \(h^{p-1}=1\bmod p^2\) reducing to \(k\), since the ratio of two such solutions is \(1+pj\) and \((1+pj)^{p-1}\equiv1-pj\bmod p^2\). The element of \(H\) reducing to \(k\) is therefore precisely \(h_k\).

For each label \(A\), the executable finds an impossible six-digit prefix in the coset orbit at some \(1\le k\le59\). To compute this prefix exactly, write \(h_k=k+pv_k\), and put \(y=(v_k+Ak)\bmod p\). The residue \((1+pA)h_k\bmod p^2\) is \(k+py\), and its first six fractional digits, interpreted as a zero-padded integer, are
\[
 \left\lfloor\frac{10^6(k+py)}{p^2}\right\rfloor
 =\left\lfloor\frac{10^6 y+\lfloor 10^6 k/p\rfloor}{p}\right\rfloor .
\]
This uses only small exact products after precomputing \(h_k\) with big integers. A six-digit word is physical precisely when successive digit steps can be taken in \(\{0,\ldots,9\}\). The number of such fixed-width words is 741,255. Checking the 59 candidates left **zero** of the \(56{,}598{,}313\) orbit labels. Exactly one label first fails at \(k=59\). Green_follow independently generated the physical-word table from ten million unrestricted input digit walks and tested a different deterministic sequence of \(k\). That independent procedure eliminated all labels after 66 samples and checked selected prefix values by direct big-integer division. Thus every unit orbit modulo \(p^2\) contains a forbidden leading block.

Leading-digit stabilization completes the proof. Boundaries of six-digit cells are terminating rationals, and none of these unit fractions is terminating. W125 previously used this same Wieferich prime in the linked-period problem for prescribed polynomial input families. This proof tests the complete square-denominator orbit language in the output direction. [Leading-period proof](RATIONAL_OUTPUT_LEADING.md) · [Exact executable](rational-output-prime-56598313.mjs) · [Rejection counts](rational-output-prime-56598313.json) · [Earlier linked-period prime work](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/h2-no-lift/FOURTH_WIEFERICH.md)
