# Enumerating the first prime factors

Every positive consecutive product is even. Starting with the prime 2, the search recursively chooses its next least prime divisor. All intervening primes are recorded as absent. At each node, the product of the chosen primes and the smallest possible remaining distinct primes gives an exact lower bound for a product with the target number of factors.

A branch ends when that bound exceeds the finite interval, when the remaining prime exceeds the larger neighbor, or when a CRT check becomes sufficiently small. A CRT leaf covers every later continuation of its prime prefix. This combines the many exact-prefix rows that differ only after the chosen least factors.

For target 31 and upper bound 58230191320850426443427939, the threshold-1000 enumeration has 188450 leaves across 344510 visited nodes. Its largest selected prime is 167. The selected support has 20, 21 or 22 primes. The complete census predicts 398584320 half-sum entries. The first 1000 leaves were checked in 0.86 seconds with 16295 CRT roots and zero potential exceptions or unresolved cases.

Six bounded fixtures compare the complete returned positive set against direct factor counting. They include all 6518 qualifying inputs for target 5 through 10000 and the empty interval. The source retains only the requested leaf interval and reports a failure if its prime table cannot close a branch.

These are ordinary exact-integer arithmetic results. Lean kernel verification remains pending. Earlier completed interval checks remain separately recorded with their original enumeration and bounds.
