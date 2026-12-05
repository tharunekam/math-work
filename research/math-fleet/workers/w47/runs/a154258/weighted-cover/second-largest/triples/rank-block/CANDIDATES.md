# Small-rank prime divisors for the 5040 block

There are 28 primes Q greater than 2200 whose Fibonacci rank z(Q) divides 5040 and satisfies z(Q) ≤ 503. They occupy 23 distinct ranks. The next divisor of 5040 above 503 is 504.

For every positive divisor d of 5040 up to 503, form the integer

\[
 C_d=\prod_{e\mid d} F_e^{\mu(d/e)}.
\]

The 50 admissible indices include every divisor of each such d. The checker evaluates the Möbius numerator and denominator exactly, checks integrality, and verifies \(F_d=\prod_{e\mid d} C_e\) at every index. The largest component has 31 decimal digits. Factoring these components gives all possible prime divisors, including primes inherited from a smaller rank. The final table uses direct Fibonacci recurrence to determine the actual rank of each large prime.

`candidates.json` records every component and its complete prime factorization, along with the ranks, periods and affected Fibonacci indices of all 28 candidates. `candidates.tsv` gives the same prime, rank and first return period in rank order. Three primes exceed 2⁶⁴−1. `lucas-certificate.json` gives the factors of Q−1 and a witness for each prime divisor at every large certificate node. The offline verifier uses integer trial division below 200,001 and verifies all 25 other primality nodes recursively.

For a large certificate node Q and each prime power pᵉ exactly dividing Q−1, the recorded base a satisfies \(a^{Q-1}=1\pmod Q\) and \(\gcd(a^{(Q-1)/p}-1,Q)=1\). For every prime divisor r of Q, the order of a modulo r therefore contains pᵉ. This holds for every p, so Q−1 divides r−1. Hence r=Q and Q is prime. This argument permits a different recorded base for each p.

For each candidate Q, direct enumeration from the state (0,1) shows that z(Q) is the first positive zero of F_n and T_Q is the first positive return of (F_n,F_(n+1)) to (0,1). The offline replay also checks all zero positions throughout that full period. All T_Q divide 10080. The table completely classifies the small-rank branch. The remaining ranks dividing 5040 are at least 504.

Run the verification from this directory. The first command uses only Python's standard library and the saved certificate.

```
python3 verify_candidates.py
python3 candidates.py > /tmp/rank-candidates.json
cmp /tmp/rank-candidates.json candidates.json
```

The second command regenerates the components and asks GNU `factor` for candidate factors, checking exact multiplication and primality. The saved Lucas certificate can be regenerated with `python3 verify_candidates.py --generate`.
