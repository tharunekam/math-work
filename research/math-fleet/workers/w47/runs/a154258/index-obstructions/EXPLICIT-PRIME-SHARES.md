# Explicit congruence classes with all prime summands above 94% and 96% of the input

Use the two supported congruence classes n≡R (mod M) in joint-four.json, one of each parity. These concrete classes impose the displayed prime-residue assignments and use a separate auxiliary prime to eliminate the exceptional small primes. Set φ=(1+√5)/2 and L_k=φ^(2k)/5. For k≡3 (mod 4320) sufficiently large the following hold for every input of the corresponding class in the stated interval.

| Input parity | Input interval n/L_k | Bound for every prime summand p |
|---|---|---|
| even | [2.228,2.229] | p>0.944 n |
| odd | [1.379,1.380] | p>0.965 n |

Each construction gives positive lower density in its input class and in the natural numbers. The constants are explicit; every input of the class in each indicated interval qualifies. In particular, the conclusion does not depend on probabilistically deleting exceptional inputs. The underlying congruences are supported: each class has an admissible seed with a reduced residual. The fixed-modulus prime number theorem on these proportional intervals gives actual witnesses in infinitely many of them. The earlier matching second-moment theorem on these same fixed-proportion windows also gives a positive fraction of inputs with logarithmically many index-disjoint prime witnesses, with constants allowed to depend on this fixed class and interval.

## Complete exclusion of the middle shifts

A shift divided by L_k differs from x=√5 φ^i+φ^(2j) by O(1/L_k), uniformly, where i=s−2k and j=t−k. For a prime summand to occur at all, the index pair must pass the original parity test and the 46 congruence tests in the packet. If some congruence fails, the prime would have to equal the corresponding divisor of the input modulus. The additional prime 433494437 and its checked input residue exclude every such equality, uniformly over all s,t. See joint-four.json and verify-bitsets.py for the complete modulus, primality evidence, seed, and original full-grid checks.

Write the exact numbers 1247/10000 and 22300/10000 for A,B in the even class, and 481/10000 and 13810/10000 for A,B in the odd class. The complete set of admissible normalized prime-compatible shifts has no x strictly between A and B. The additional checker reads the original CRT packet and evaluates all comparisons in Q(φ) by integer arithmetic. It uses the following exhaustive partition.

* If i≥5 or j≥4, that summand alone reaches B. If i,j≤−13, their sum is at most A.
* For −12≤i≤4 and j≤−13, the entire tail lies between √5 φ^i and √5 φ^i+φ^(−26). If this band meets (A,B), fix s≡2k+i mod 4320 and test all 4,320 free squared-index residues. Five critical rows in the even class and six in the odd class all fail.
* For −12≤j≤3 and i≤−13 use the band [φ^(2j),φ^(2j)+√5 φ^(−13)]. The corresponding three even and four odd columns all fail for every free linear index.
* In the finite rectangle the checker finds 93 even-class pairs whose numerical shift is strictly in the forbidden interval and 101 odd-class pairs. Every one fails parity or one of the assigned prime congruences.

For n in either displayed window, n/L_k stays strictly below B. Thus a genuine shift below n is at most A L_k+O(1). For large k the even ratio is bounded by 0.1247/2.228+o(1)<0.056 and the odd ratio by 0.0481/1.379+o(1)<0.035, proving both assertions. The index scales repeat with a fixed geometric ratio φ^8640. The last complete selected interval below any large cutoff has length bounded below by a fixed positive multiple of the cutoff, and the congruence class occupies a fixed positive fraction in that interval.

Run `node filtered-relative-gaps.mjs joint-four.json`. The cutoff of 12 is only a partition for the exact tail calculation; no unsearched indices are discarded.
