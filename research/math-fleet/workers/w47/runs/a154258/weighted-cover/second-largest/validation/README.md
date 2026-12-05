# Independent check of the second-largest prime bound at 97

All 24 odd primes at most 97 may each choose an arbitrary residue. Even allowing ten further unrestricted shifts on the even-input test (twelve on the odd-input test), those choices cannot cover the entire height-10¹³ shift set.

The generator uses ascending prime order. At each branch it tries every residue in that column, including residues that remove no surviving row. Its cuts use row weights between 0 and 128. If the sum of surviving weights exceeds 128 times the free omission count plus the sum, over remaining primes, of the maximum weight in one residue class, then no completion exists. Bounded additive subgradient updates help find weights. Their convergence plays no role in the proof.

The recorded trees contain every branching decision and every final vector of integer weights. The Python verifier reconstructs shifts from their Fibonacci definition, visits every residue of every branched prime, and verifies each leaf inequality. It does not implement the generator's weight-update rule. It also exhausts all nonempty subsets of a 2-by-3 table, all weights in {0,1,2}, and every omission allowance, testing the cut against direct enumeration.

| Input parity | Shifts | Free omissions | Branch nodes | Independently verified inequalities |
|---|---:|---:|---:|---:|
| Even | 830 | 10 | 171 | 1,721 |
| Odd | 840 | 12 | 135 | 1,297 |

The independent occupancy computation bounds the number of these shifts covered by one prime greater than 2000 at 10 and 12, respectively. If the largest prime is at least 2203 and the second-largest were at most 97, all prime classes except the largest would come from these 24 columns. The free omission test would then succeed. Thus the second-largest prime must be at least 101. Together with the previously proved count of at least 25 distinct odd prime divisors, this gives the radical lower bound 2644308189081287041561028283957514024965, attained in the integer minimization by the 23 smallest odd primes, 101 and 2203. This concerns counterexample progressions; isolated exceptional inputs remain possible.

To replay both proof trees, run from the workspace root:

```sh
python3 research/second-largest/validation/replay.py
```

To regenerate them, compile check97.cpp with a C++17 compiler. Its arguments are input parity (0 or 1), followed by an optional binary output path. Compress the binary with GNU gzip's -n -9 flags to reproduce the archived bytes.
