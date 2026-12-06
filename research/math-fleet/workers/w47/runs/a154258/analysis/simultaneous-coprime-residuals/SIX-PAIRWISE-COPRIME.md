# Six pairwise coprime odd candidates at every integer from 33

For every integer \(n\ge 33\), six distinct genuine Sun shifts \(h_i=F_{s_i}+F_{t_i}^2\) give odd integers \(n-h_i\ge 3\) whose prime-factor sets are pairwise disjoint. Each \(s_i,t_i\ge2\), at least one of the Fibonacci summands is odd, and \(h_i\le1161\). The other nonnegative inputs admitting six such shifts are 28 and 29. In particular the threshold 33 is exact. The statement applies equally to inputs of either parity. It concerns entire prime-factor sets of the six candidates and makes no claim that any given candidate is itself prime.

The certificate lists 37 six-element rows. Each entry carries its actual Fibonacci indices and its shift value. Through 1259, the table supplies a row for every valid input. For each listed failure only inputs through 32 need be inspected. Enumerating every pair \((s,t)\) under the input bound and every six-element subset of the resulting odd residuals gives a noncoprime pair in each subset. Monotonicity and the first Fibonacci number exceeding 32 justify the enumeration.

Above 1259, write \(n=1260+r+210k\) for \(0\le r<210\). The 210 entries of the second table select one of 21 rows. In that row, every representative residual \(1260+r-h_i\) is odd, at least three, and the six are pairwise coprime. Every pair difference \(|h_i-h_j|\) divides \(210^7\). If a prime \(p\) divided two residuals after the translation by \(210k\), then \(p\mid h_i-h_j\), hence \(p\mid210\). It would also divide both representative residuals, contradicting their checked gcd of one. This proves the result for every higher input by a single finite check.

For example the six residuals at 33 arising from shifts 2, 4, 6, 10, 14 and 22 are 31, 29, 27, 23, 19 and 11. Every choice of one prime factor from each residual yields six distinct primes. More strongly, factors beyond the least prime factor cannot coincide across different residuals either.

The standalone deterministic checker is `verify-six.py`. The certificate is `six-certificate.json`.
