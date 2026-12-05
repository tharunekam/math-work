# Excluding all covers from 505 explicitly determined odd primes

For a fixed parity, let a cover choose an arbitrary residue for each allowed odd prime. The tests use admissible Fibonacci index pairs from that parity, with the same admissibility convention as the period-480 receipt. No choice of residues covers all of them after the following exact lifting argument.

The universe is the 463 odd primes of exact Pisano period at most 480, plus the 42 odd primes with period above 480 enumerated in pisano-spectrum-six.json. The inputs for the shorter-period primes, all 51 original density-deletion layers, both conditioned q=11 cases, and the C++ checker are the period-upper files in this worker. The longer-period list has recursive primality certificates and a separate arithmetic verifier in the current directory. The replayer checks that every original layer's gcd with its outside stride is unchanged after adding the 42. The outside stride for the 31-member conditioned q=11 group grows by a factor of nine. Its fiber sizes and all auxiliary residues modulo the original conditioning modulus are unchanged. Its combined peak bounds remain 120 out of 121 (even parity), and 115 out of 121 (odd parity). Thus the 505-prime cover would give a cover by the 137 surviving primes.

Remove the 20 remaining periods divisible by 25 and the 12 divisible by 243. These two groups are disjoint. The lcm of six and all 105 retained periods is S=725760. For a base pair (s,t) consider s+Si and t+Sj. The value F_(s+Si)+F_(t+Sj)^2 at a prime of period T runs through a fiber of side e=T/gcd(T,S), with uniform multiplicity among the e² pairs. The first group uses e=5. The second uses e dividing 9. For each prime compute the maximum frequency of any single target residue over that fiber. On each base pair in the certificate the sum of these upper bounds is strictly below 25 out of 25 and 81 out of 81 respectively, after scaling to those denominators. Therefore at least one lift avoids every chosen residue in the first group and another lift avoids every chosen residue in the second group. Apply the Chinese remainder theorem independently in i and j modulo 5 and 9 to realize both simultaneously. All 105 retained labels and the parity of the original pair survive. This implication is only needed on the sampled base pairs, so omitted base pairs need no fiber certificate.

For each parity, 24,576 such base pairs are tested in the retained 105 columns. Every possible choice of target labels is ruled out by the weighted exhaustive search in check-packed.cpp. The exact search returns false in 2,104 nodes (even) and 2,601 nodes (odd). A fresh rebuild reproduced both packed label matrices and full tab-separated fiber-cap traces byte for byte. The finite exclusion allows arbitrary numbers of primes from this specified universe. It does not address unrestricted periods outside the 505-prime universe.

## Replay

With Python, NumPy and a C++17 compiler, from this directory run the following commands. The worker's previously checked period-480 inputs and six-prime spectrum catalogue must be present at their checked-in paths.

```sh
python verify-505.py --parity 0 --output /tmp/a154258-505
python verify-505.py --parity 1 --output /tmp/a154258-505
```

The file point505-traces.zip stores each chosen base as a zero-based ordinal in the deterministic pair_sample(73728, parity, 35117) sequence and its two fiber caps. Each record is four bytes in little-endian order: uint16 ordinal, uint8 numerator over 25, uint8 numerator over 81. The full text traces and packed label matrices are reconstructed by the commands above. Both checksums, compiler version and complete clean output are in point505-receipt.json.
