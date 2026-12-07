# A finite quadratic-residue lower bound for prime matching

Let \(h_{\mathbb P}(n)\) be the least number of consecutive integer slots sufficient, at every translate, to assign distinct multiples to all primes at most \(n\). An interval \((m,m+L)\) with integral endpoints has \(L-1\) slots. The all-divisor matching width is at least the prime matching width.

For integers \(n\ge2\), put \(P_n=\pi(n)-\pi(n/2)\). Let \(Q\le n/2\) be a product of distinct odd primes, with the empty product allowed, and set

\[
\delta(Q)=\prod_{q\mid Q}\frac{1+1/q}{2}.
\]

**Finite bound.** Every universal prime matching width \(H\) satisfies

\[
P_n\le H\left\lceil\frac{2H}{n}\right\rceil\delta(Q),
\qquad
H\ge\frac n4\left(\sqrt{1+\frac{8P_n}{n\delta(Q)}}-1\right).
\tag{1}
\]

Taking the largest initial odd primorial \(Q\le n/2\) recovers Chen and Korsky's Theorem 1.3,

\[
h_{\mathbb P}(n)\ge n\exp\!\left(\left(\frac{\log2}{2}-o(1)\right)
\frac{\log n}{\log\log n}\right).
\tag{2}
\]

Their proof uses quadratic compression and a set of primes in a short interval. The proof of (1) averages the occupied slots over shifts modulo \(Q\) and uses the whole band \((n/2,n]\). The coefficient in (2) is the published one.

## Counting shifts

Take pairwise coprime positive integers \(D\), a positive modulus \(Q\), and positive integers \(k,H\) with \(H\le kr\) for all \(r\in D\). Suppose all translates of \(H\) slots admit a matching for \(D\). Suppose \(A\subseteq\mathbb Z/Q\mathbb Z\) contains a progression \(x_r+jr\), \(0\le j<k\), for each \(r\in D\). Then

\[
\sum_{r\in D}\min(r,Q)\le H|A|.
\tag{3}
\]

For a shift \(s\bmod Q\), let \(u_r\in[0,Q)\) represent \(x_r+s\) and keep \(r\) if \(u_r<r\). Exactly \(\min(r,Q)\) shifts keep each \(r\). The Chinese remainder theorem gives a positive \(z\) with \(z\equiv-u_r\pmod r\) for all retained rows. A matched slot \(z+y\), \(0\le y<H\), therefore has \(y=u_r+jr\) for an integer \(j\ge0\), since \(0\le u_r<r\). Also \(jr\le y<H\le kr\), so \(j<k\). Hence \(y\bmod Q\) belongs to \(A+s\). All matched slots are distinct. The number retained is bounded by the number of slots \(0\le y<H\) with this residue condition. Summing over shifts counts each slot exactly \(|A|\) times, proving (3). For \(r>Q\), every representative \(u_r\) is already in the first period modulo \(r\), so all \(Q\) shifts keep the row. The CRT moduli are the retained rows themselves.

## Quadratic compression

Set \(k=\lceil2H/n\rceil\) and take \(D\) to be the primes in \((n/2,n]\). Define

\[
A=\bigcup_{0\le j<k}\{d^2+jd\pmod Q:d\in\mathbb Z/Q\mathbb Z\}.
\]

Every direction \(r\) has the progression starting at \(r^2\). For each fixed \(j\) and odd prime \(q\mid Q\), completing the square shows that \(d^2+jd\) has exactly \((q+1)/2\) values modulo \(q\). CRT makes the image size modulo \(Q\) equal to \(Q\delta(Q)\). A union bound gives \(|A|\le kQ\delta(Q)\). Here \(r>n/2\ge Q\) and \(kr\ge H\). Substitution in (3) and cancellation of \(Q\) give the first inequality of (1). The second follows from \(\lceil2H/n\rceil\le 2H/n+1\).

## Elementary prime estimates

The dyadic estimate \(P_n\gg n/\log n\) suffices. For completeness, let \(\vartheta(x)=\sum_{p\le x}\log p\). From \(\vartheta(2m)-\vartheta(m)\le\log\binom{2m}{m}\le2m\log2\), dyadic summation with rounding gives \(\vartheta(x)\le2x\log2+O(\log^2 x)\). Also \(\log\binom{2m}{m}\ge2m\log2-\log(2m+1)\). Each prime \(p\le\sqrt{2m}\) contributes at most \(\log(2m)\) to this logarithm, by the factorial valuation formula. Larger primes contribute at most once, and those in \((2m/3,m]\) contribute zero. Thus

\[
\vartheta(2m)-\vartheta(m)\ge
2m\log2-\vartheta(2m/3)-O(\sqrt m\log m)
\ge(\tfrac23\log2-o(1))m.
\]

Taking \(m=\lfloor n/2\rfloor\) gives the asserted dyadic estimate. In particular the \(i\)-th odd prime \(q_i\) satisfies \(i+1\le q_i\ll i\log(i+1)\). Hence \(\log Q_t\sim t\log t\) for \(Q_t=\prod_{i=1}^t q_i\), by summing \(\log q_i\). For maximal \(t\) with \(Q_t\le n/2\), the next factor costs \(O(\log t)\) in the logarithm, giving \(t\sim\log n/\log\log n\). Moreover

\[
\log\frac1{\delta(Q_t)}
=t\log2-\sum_{i\le t}\log(1+1/q_i)=t\log2+O(\log(t+1)).
\]

For large \(n\), \(P_n>0\) and \(H\ge r>n/2\) for any \(r\in D\), since \(r-1\) consecutive slots can miss every multiple of \(r\). Thus \(\lceil2H/n\rceil\le4H/n\). Equation (1) now gives \(\log(H/n)\ge\tfrac12\log(1/\delta(Q_t))-\tfrac12\log\log n-O(1)\), proving (2).

## Sources

- Chen and Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Theorem 1.3 and Section 5, particularly Lemmas 5.1 and 5.2. [Paper](https://arxiv.org/html/2607.26450v2)
- Green and Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, Section 5, for the quadratic-residue construction. [Paper](https://doi.org/10.1007/s10998-018-0270-z)
