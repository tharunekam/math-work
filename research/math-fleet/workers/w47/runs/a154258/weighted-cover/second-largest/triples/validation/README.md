# Independent replay of the B151 three-position certificate

`replay.py` takes only the published JSON as input. It uses Python's standard library and regenerates every Fibonacci period, lift, sample pair, residue and finite search. The argument assumes the earlier necessary conditions of at least 25 odd prime factors and a largest prime at least 2203.

For each proposed lift, the verifier recomputes the least common multiple of 6 and the periods of the primes outside the removed group. At each removed prime it aggregates the three distinct linear residues for each index in an orbit and separately counts the quadratic residues for the other index orbit. The modular convolution gives exactly the number of index pairs lost to each forbidden residue. It checks every recorded rational fraction, adds the costs and verifies that every group total is strictly below one. Choosing the two lift coordinates independently and uniformly modulo their common orbit multiple realizes these marginal counts simultaneously. The union bound gives a joint survivor for each group in reverse removal order.

For the finite cores, the checker reconstructs all 8192 ordered pairs in each parity from the published PRNG data and transcribes the admissibility filter in terms of the number of odd Fibonacci terms. A direct byte comparison against the C++ generator also matched all 16,384 ordered pairs. The SHA-256 digests of the decimal pair streams are `3ff5405b64fd8d61f2bbb2cd851ed95720c3a6d7d37db5a4f057452a2afd6f3e` for even input and `2d88d59b747f186c7c15d085aeb99aafee45f6fad8ea23d2fd132fa634be600d` for odd input. Each choice of residue at a prime is a bit mask of the rows it meets. The fixed ascending-prime DFS branches over every residue. A leaf whose rows survive some previous choices can be pruned when

```
weight(surviving rows) > sum over remaining primes of the maximum weight hit by one residue.
```

Each row weight lies in {0,…,7}. At the first iteration all weights are one. On later iterations, bit masks add one to rows missed by every selected maximizing residue and subtract one from multiply hit rows, with saturation. Each upper bound uses the exact weights of that iteration. Overlapping contributions from different primes sum to an upper bound on the weight of their union. Coverable test cases with equality in this inequality exercise the strict comparison. Every finite search uses the same fixed branch order, including when some residue choices meet all the same rows.

The replay closed all 22 obligations in 10 distinct searches totaling 58,282 nodes. It matched all 249 rational lift costs across 121 removals, using 44 distinct coset convolutions. The least strict union-bound margin is 1/3. A direct brute-force cross-check agrees on 735 tiny cases, including 577 coverable cases and 213 coverable cases at exact capacity. A separate native bitset implementation reproduced the complete Python receipt byte for byte.

The gcd of the eleven strides is 48. If one extra prime met every surviving shift it would divide the determinant of each three-position family and hence the square of each stride's Fibonacci number. Strong divisibility forces it to divide F₄₈. Trial division and multiplication reconstruct its full prime factorization; its largest prime factor is 1103. This proves, given the earlier largest-prime result, that the second-largest odd prime divisor of a covering step is at least 157. Combining the two prime bounds with the earlier prime-count result gives a minimum odd radical of 4110459264215465995297836045359700019005.

```
python3 replay.py > /tmp/independent-b151.json
cmp /tmp/independent-b151.json receipt.json
```
