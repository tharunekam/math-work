# Excluding small normalized joint conductors with unclassified primes

Let M be a common multiple of T_p/gcd(T_p,6) for the odd primes in a putative Fibonacci cover, where T_p is the Pisano period at p. Write W(M)=v_2(M)+[M odd]+sum_{q odd prime}(q-1)v_q(M)/2. If W(M) is at most seven, divisibility maximality reduces the claim to a list of 26 integers. The listed maximum is 1458. For each of the 26, in each admissible parity, the evaluator disproves every choice of residues even after relaxing the constraints on the incompletely factored part. Thus the actual normalized joint conductor of any such cover must have W(M) at least eight.

A prime in a sector divides G=gcd(F_(6M),F_(6M+1)-1) because T_p divides 6M. This necessary condition alone suffices. Enumerate all primes through K=1000000 by the sieve of Eratosthenes. Remove their full valuations from G, together with the full valuations of explicitly listed primes between K and K². Every listed extra prime is checked by complete trial division to its square root. The odd removed primes form the explicit universe. For the remainder E, every prime divisor is greater than K. Its number of distinct prime divisors is at most the greatest h with (K+1)^h <= E. This bound and the factor divisions use integer arithmetic. E need never be split into primes.

Set X to the lcm of the 26 remainders. In each parity we give 2048 index pairs, all indices at least two, with distinct integer values v=F_s+F_t². For each pair of sample values v,w the replayer checks gcd(X,v-w)=1. An omitted prime in a given sector therefore takes each sample residue at most once. Grant that sector h arbitrarily selected sample positions, one for each possible unclassified prime, regardless of whether such primes exist or the target residues are compatible. At worst h=138. A true cover would cover the entire sample with these positions and one residue per explicit odd prime.

The search propagates exact integer weights on remaining positions. For each explicit prime it takes the maximum mass of a residue class, adds those maxima across the remaining columns, and adds the largest h individual weights for the unrestricted positions. A strict shortfall is a valid exclusion. Otherwise the search branches on one column, requiring any selected class to supply at least the shortfall left by the union bound for all other columns. An unused column can be assigned a nonempty class for free. A positive answer would mean only that this relaxed sample was coverable. Both parities were actually excluded in all 26 sectors.

The complete data and results for weight seven are in weight7-receipts.zip. The archive includes every tested index pair, every cofactor, all trial-certified divisors, the 52 complete search outputs, and both checker logs. The initial implementation and the separate in-repository integer-histogram replay gave identical 52 verdicts and search-node counts. Both used 158 nodes in total.

## Replay

The certificate and search depend on Python 3.11 or later and NumPy. The ZIP archive can supply the exact stored samples or they can be regenerated.

```sh
unzip weight7-receipts.zip -d /tmp/a154258-weight7-archived
python conductor-wildcards.py --rank 7 --existing-points /tmp/a154258-weight7-archived --output /tmp/a154258-weight7
python check-wildcards.py /tmp/a154258-weight7
```

Omit the existing-points option to regenerate the samples in their deterministic order. This finite result still leaves larger conductors open.
