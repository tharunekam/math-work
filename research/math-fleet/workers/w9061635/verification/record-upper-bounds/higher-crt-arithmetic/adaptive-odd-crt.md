# Parity and bounded-memory CRT enumeration

Every consecutive product has the prime divisor 2. The revised arithmetic checker constructs CRT coordinates for the odd selected primes, while its exact prefix, lower product bound and residual factor count include 2. Repeated periods modulo the odd support recover both parities of every integer in the interval.

Four exhaustive positive-case regressions compare the full and odd-support CRT representations. Their complete positive sets, raw candidates, exact-prefix matches, power divisions and residual tests agree. The tests include all 6518 indices having at least five distinct prime factors in their consecutive product through 10000. The odd support reduces the number of half-list entries by one quarter or one third according to the support cardinality.

The constructor accepts an optional half-open interval of pattern indices. It enumerates the entire canonical family to obtain the exact class count and retains the requested interval in memory. Its checker verifies that the requested execution range lies inside that retained interval. Independent partition tests recover every positive case and the complete raw-candidate count.

The index-30 size-22 pilot retains 1000 of 1225815 classes. It reproduces all 46080 candidate roots of the full-memory execution and uses 3072000 half-list entries. Its standalone replay is given below.

```sh
node adaptive-odd-crt.cjs 31 117856939876894379285296094 32 22 0 1000 10000
```

These receipts record ordinary exact-integer arithmetic. Native Lean verification of the larger certificate remains pending on the measured kernel pilot.
