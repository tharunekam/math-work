# Independent review of the odd-residue and Goldbach consequence

I reviewed odd-residue-obstruction.md at SHA-256 7cec2dc8223a1624868080f80da7c4efba38d568c43ccce72f86c5ef052393f2. Its complementary-class calculation, sieve-surrogate counterexample, multiplicative-character formula and necessary consequence for representations of even multiples of a prime are correct. The note makes a conditional consequence of A203529 and an unconditional result for a surrogate. It establishes no Goldbach theorem for the genuine primes without that hypothesis.

At \(X=kp\), write \(T_a\) for the number of deletions in class \(a\), \(x_a=k-T_a\) for the surviving count, \(t=|T|\), \(n=X-t\), and \(s=n\bmod p\). For odd \(p\), \(2P_p=\sum_a x_a x_{-a}-x_0\), whereas \(2D_p=n^2/p-n+s(p-s)/p\). Expansion gives
\[
 2(P_p-D_p)=n-k+T_0-\frac{s(p-s)}p-\frac{t^2}p+\sum_aT_aT_{-a}.
\]
When \(p^2>2X\), the full valuation difference is \(P_p-D_p\), which is one half of the displayed right side. This clarification avoids a possible ambiguity in the phrase “this difference.” The subsequent calculations use the right factor.

I independently counted 2,371 primes through 21,100 by trial division, 2,375 eligible small-wheel survivors for the alternative deletion, and 18,729 integers in the resulting prefix surrogate. Counting complementary residues incrementally gives \(s=161,\,P_{211}=817851,\,D_{211}=821876\), hence surplus \(-4025\). In the fixed-\(W\) extension, the listed prime divisors of \(W\) lie in the relevant half of the residue classes for all sufficiently large \(p\); the only deleted zero residue is \(p\). The selected deletions have positive-density capacity, and \(t^2/(pX)\sim k/\log^2X\to\infty\) at \(k=\lfloor p^{1/3}\rfloor\). This proves the claimed surrogate obstruction.

For genuine primes \(T_0=1\). Character orthogonality leaves a principal contribution \(1+(t-1)^2/(p-1)-t^2/p=(t-p)^2/[p(p-1)]\), plus the even nonprincipal energy minus odd energy divided by \(p-1\). This is exactly the specialization of the [independently derived arbitrary-cutoff formula](prime-energy-bridge.md) at vanishing rounding vector \(\varepsilon_a=0\).

Finally fix \(C>1\), put \(k=\lceil C(\log p)^2\rceil\), and take \(X=kp\). Then \(X\) is a composite cutoff and \(p^2>2X\) for sufficiently large \(p\). By the asserted integral quotient, \(P_p-D_p\ge0\), whence
\[
 \sum_a T_a T_{-a}\ge t^2/p-n+k-1+s(p-s)/p
 \ge (C-1+o(1))X .
\]
The prime number theorem gives \(t^2/(pX)=k/\log^2X\,(1+o(1))\to C\). The sum on the left counts ordered pairs. There are at most \(2k\) possible sums divisible by \(p\), each with at most two ordered pairs having an even prime summand. Also only \((p,p)\) can have two equal summands. Every remaining pair has sum \(2mp\), \(1\le m\le k\). After removing \(O(k)\) bad pairs, the average over the \(k\) possible even targets is at least \((C-1+o(1))p\) ordered distinct odd-prime pairs. The corresponding lower bound on unordered representations has an additional factor one half, as expected. Taking \(C=2\) indeed implies at least \(p/2\) ordered representations for some target for sufficiently large \(p\). The source explicitly specifies ordered representations; no factor-of-two correction to that assertion is needed.

This review makes no claim about literature priority or the independent known status of that Goldbach-type statement.
