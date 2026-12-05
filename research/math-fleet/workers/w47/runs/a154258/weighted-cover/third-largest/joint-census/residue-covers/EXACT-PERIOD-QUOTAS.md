# Prime-count bounds by exact Pisano period

The 74 maximal normalized conductors of weight ten involve 293 distinct arithmetic groups. The largest upper bound for the number of omitted odd primes is now 2,298, compared with 4,097 from the earlier size-only bound. The arithmetic isolated 98 distinct factors and proved 20 of the remaining cofactors prime. The largest such prime is 94,491,842,183,551,489.

For each conductor \(M\), start with the earlier cofactor of \(\gcd(F_{6M},F_{6M+1}-1)\), all of whose prime factors exceed \(10^6\). Visit the divisors \(d\mid6M\) in increasing order. At each divisor remove the complete remaining valuation of every prime dividing both \(F_d\) and \(F_{d+1}-1\). Its exact Pisano period is \(d\), because the period divides every return time and the smallest return time was itself visited.

For an omitted prime \(p\), the roots \(\alpha,\beta\) of \(X^2-X-1\) are distinct. If they lie in \(\mathbb F_p\), the Fibonacci companion matrix diagonalizes and its period divides \(p-1\). Otherwise Frobenius interchanges the roots in \(\mathbb F_{p^2}\), giving \(\alpha^{p+1}=\beta^{p+1}=\alpha\beta=-1\). The period then divides \(2(p+1)\). Every prime of exact period \(d\) is therefore \(1\bmod d\) or \(-1\bmod(d/\gcd(d,2))\).

The calculation tests both progressions up to \(L=\min(10^{12},10^6+500000d)\), retaining the original cutoff for groups already bounded by one prime. Divide out all valuations of each detected prime, then let \(E\) be the remainder. Its prime divisors are greater than \(L\), so at most the greatest \(h\) with \((L+1)^h\le E\) remain. If \(1<E<(L+1)^2\), then \(E\) itself is prime. Adding the distinct removed primes and summing over the disjoint period groups gives the sector quota. The construction tested 69,321,131 prime candidates; the published verifier independently reconstructs all groups and sieves both progressions.

Run `python verify-period-quotas.py weight10-period-quotas.json` from this directory.
