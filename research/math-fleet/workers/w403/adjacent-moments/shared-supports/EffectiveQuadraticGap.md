# An effective gap in the binary support differences at factorial-order distance two

Let \(S,T\) be finite sets of positive exponents of odd cardinalities \(c,n\), respectively. Write \(W_1(S)\) for the ordinary factorial moment and \(W_3(T)\) for the rising-factorial moment starting at 3, both with weights \(2^i\). Suppose \(|c-n-2|=2\) and set \(p=\min(c,n+2)\). If the two moments are equal, **there is an exponent \(i\) with**
\[
          1003<i<\lceil\log_2 p\rceil
          \quad\text{that belongs to exactly one of }S,T.
\]
This covers both \(c=n\) and \(c=n+4\), at all heights. There is no bound on the number, direction or positions of the other differences, or on the common support. The hypothesis of adjacency in the registered exceptional support is unnecessary for this conclusion.

There is also a version with a moving interval. Put \(m=\lfloor\log_2 p\rfloor\). For each integer \(h\ge0\) with \(m\ge9h+244\), there must be a disagreement strictly between \(h\) and
\[
                  \left\lceil (497+18h+8m)/10\right\rceil .
\]
The theorem supplies an effective restriction in these two cardinality classes. The full adjacent-support statement remains open. Our earlier result for arbitrary fixed order gaps uses Ridout's theorem and has a qualitative large-order threshold. [Earlier signed-block result](SignedBlocks.md)

## The square discrepancy

The complete earlier gap-two calculation excludes \(p\le2^{1001}\). For larger \(p\), let \(q=p+2,\ P=(p+1)(p+2)\). The leading products and the floor constraint give
\[
            K A_p=P A_q,\qquad K=2^J,\quad J=2m+1,\quad
            p=\lfloor 2^m\sqrt2\rfloor-1.
\]
Here \(A_v\) is the moment on the side of terminal factorial order \(v\), divided by its leading monomial. The sides have the same minimum exponent. Thus \(2^m<p<2^{m+1}\), \(J\ge2003\), and \(p\) is odd. [Gap-two floor argument](../mask-distribution/SparseCardinalities.md) · [Completed range](../sparse-cardinalities/quadratic-complete.json)

Write \(r,s\) for the sums of the reciprocal weights on the sides of orders \(p,q\), and \(D=r-s\). Each sum is less than 1. The common least weight \(M\) gives \(s<2/M\le2r\). The least exponent cancels in \(D\), so both \(|D|\) and the absolute value of every initial signed sum are at most \(1/2\).

If \(e_j\) is the \(j\)-th elementary symmetric function of the reciprocal weights on a side of order \(v\), its normalized degree-\(j\) correction is \(e_j/[v(v-1)\cdots(v-j+1)]\). Consecutive terms have ratio at most \(1/v\), since \((j+1)e_{j+1}\le e_j\) and \((j+1)(v-j)\ge v\) for \(0\le j<v\). Consequently
\[
 A_p=1+r/p+u,\quad 0\le u\le1/[p(p-1)],\qquad
 A_q=1+s/q+w,\quad 0\le w\le1/[q(q-1)] .
\]
The tail after degree two is at most \(1/[q^2(q-1)]\), and \(e_2\le s^2/2\). Since \(q(q-1)=P\), this gives \(Pw\le s^2/2+1/q\).

Define \(E=K-P+pD\). Directly from \(KA_p=PA_q\),
\[
 E A_p=s-(3+2/p)r+P(w-u)+D(r+pu).
\]
For \(p\ge100\), \(P/[p(p-1)]\le11/10\) and \(pu\le1/(p-1)\). The absolute values of the three displayed terms are bounded by \(3+2/p,\ 11/10,\ (1+1/(p-1))/2\), respectively, so \(|E|<5\). We also have \(E<2/(p-1)\). Indeed,
\[
 E A_p\le s-3r+s^2/2+\max(D,0)r+1/q+1/[2(p-1)].
\]
When \(D\le0\), \(s+s^2/2\le3s/2\le3r\). When \(D>0\), \(s\le r\) and \(D\le1/2\), so the same first four terms have nonpositive sum.

## A test for an empty interval

Suppose every disagreement is at an index \(i\le h\) or at an index \(i\ge v\), where \(h\ge0\) and \(v\ge1\). Their signed sum on indices \(i\le h\) has the form \(a/2^h\), with \(a\) an integer. Denote this sum by \(d\), using the orientation of \(D\). The remaining absolute tail is at most \(2^{1-v}\). Define
\[
 X=(2p+3)2^h-a,\qquad L=X^2-2^{J+2h+2}.
\]
This is a nonzero integer since the exponent \(J+2h+2\) is odd. Its exact scaled value is
\[
       \frac{L}{4\cdot4^h}
          =p(D-d)+(3-d)^2/4-2-E .
\]
The middle term lies between \(-7/16\) and \(17/16\).

First take \(v=m+1\). Then \(p2^{1-v}<\sqrt2<3/2\). The bounds on \(E\) give
\[
                 -8\cdot4^h<L<31\cdot4^h.
\]
Beukers's Corollary 1 gives \(N<435+10\log_2|L|\) for any integral solution \(X^2-L=2^N,\ L\ne0\). Applying it with \(N=J+2h+2\) gives \(J<483+18h\). [F. Beukers, *On the generalized Ramanujan–Nagell equation I*, §3, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf)

At \(h=1003\), only the 8,267 odd \(J\) with \(2003\le J<18537\) remain, and 4,103 of those yield odd \(p\). Since \(|a|\le2^{h-1}\), the allowed integers \(X\) form an explicit interval around \((2p+3)2^h\). Testing the nearest integers on either side of \(\sqrt{2^{J+2h+2}}\) within that interval leaves no row satisfying the signed bound. An independent digit-by-digit square-root computation and signed-interval search agree on every count. At \(h=1004\) this particular test retains \(J=2013\), a candidate for the necessary inequality only. [Exact verifier](verify-effective-quadratic-gap.js) · [Replay output](effective-quadratic-gap.json)

Finally, if \(v\le m+1\), then \(U=2^{1+J/2-v}\ge1\). From the exact identity, \(|L|<4\cdot4^h(7+U)\le2^{2h+6+J/2-v}\). The same corollary implies
\[
                  10v<493+18h+4J=497+18h+8m .
\]
For \(m\ge9h+244\), the ceiling in the moving-interval theorem is at most \(m+1\). Choosing that endpoint violates the strict inequality, completing the proof.
