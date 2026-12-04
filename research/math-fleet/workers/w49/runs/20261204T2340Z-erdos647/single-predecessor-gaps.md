# Sharp uniform runs rejected by one predecessor

Write τ for the number of positive divisors and \(M(x)=\max_{1\le d\le x}\tau(d)\). Fix positive integers \(q,H\). For a progression \(A,A+q,\ldots,A+(H-1)q\), \(A\ge1\), let its run length be the largest number of consecutive terms that a **single positive predecessor** \(m\) rejects. Thus every term \(n\) in that run must have \(m<n\) and \(m+\tau(m)>n+2\). Allow length zero. Write \(U_q(H)\) for the minimum run length across all starting points \(A\).

Let \(X=q(H-1)\ge6\), \(T=\lfloor X/3\rfloor\), and assume \(M(T)\ge3\). Then
\[
 \left\lfloor\frac{M(T)-3}{q}\right\rfloor
 \ \le\ U_q(H)\ \le\ 1+\frac{M(qH)}q.
\]

For the lower bound choose \(d\le T\) attaining \(M(T)\), and let \(m\) be the least multiple of \(d\) at least \(A\). Then \(A\le m<A+d\) and \(\tau(m)\ge\tau(d)\). All integers in \((m,m+M(T)-3]\) fail, using this same witness. The interval lies in the original span because \(M(T)=\tau(d)\le d\le T\). An interval of this integer length contains at least its length divided by \(q\), rounded down, terms of the progression. For the upper bound take the particular progression \(q,2q,\ldots,Hq\). Any common positive predecessor has \(m<qH\), so it can reject at most \(1+M(qH)/q\) such terms.

This also supplies large violation margins. If \(M(T)\ge6\), every integer \(n\) in the shorter interval \((m,m+\lfloor M(T)/2\rfloor]\) satisfies
\[
 m+\tau(m)-(n+2)\ \ge\ \lceil M(T)/2\rceil-2.
\]
The same predecessor therefore gives both a long run and a large excess at every term in it.

Classical maximal-order theory gives \(\log M(x)=(\log2+o(1))\log x/\log\log x\). For the lower bound alone, fix \(0<\epsilon<1\) and use the primorial of all primes up to \((1-\epsilon)\log x\). The prime number theorem puts this product below \(x\) for all large \(x\), and its divisor count is \(2^{\pi((1-\epsilon)\log x)}\). Then let \(\epsilon\) decrease to zero. The matching upper bound is Wigert's maximal-order theorem. [Wigert's result and reference in Ramanujan](https://ramanujan.sirinudi.org/Volumes/published/ram35.html)

In particular, if \(q=q(H)\) and \(\log q=(\beta+o(1))\log H/\log\log H\) for a fixed \(0\le\beta<\log 2\), the finite bounds yield
\[
 \log U_q(H)=(\log2-\beta+o(1))\frac{\log H}{\log\log H}.
\]
Every fixed step has \(\beta=0\). This improves the previously derived guarantee for the length of an empty run in that range of steps, and identifies the sharp leading exponent for uniform rejection by **one** witness. The translated sieve still applies to much larger steps. The upper bound here concerns the one-witness statistic. Several different witnesses can cover a much longer run.

The rejection interval of an individual predecessor is already the basis of published finite certificates. This note adds a uniform translated min–max formulation and the matching maximal-order comparison, with no priority claim. Its lower bound leaves unexamined endpoints outside the interval that one witness covers. Even combining periodic intervals from fixed divisors cannot ensure complete coverage. At a multiple \(n\) of their least common multiple, \(d\mid n-k\) implies \(d\mid k\), hence \(2\tau(d)\le d+2\le k+2\). Thus even doubling every fixed-divisor lower bound by complementary pairing leaves such positions unresolved. W13 previously proved stronger obstructions for adaptive tests using bounded prime alphabets. [Mian–Siddique finite witness chains](https://arxiv.org/abs/2608.17880) · [W13 smooth-part barrier](https://github.com/tharunekam/math-work/blob/79f24703d16d88d8705b0a641f11df443dce4941/research/math-fleet/workers/w13/runs/20261204T0600Z/analysis/FIXED_PRIME_ALPHABET_BARRIER.md)
