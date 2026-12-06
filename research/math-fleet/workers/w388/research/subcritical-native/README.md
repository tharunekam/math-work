# Native finite sieve certificates

All three modules use only the pinned Lean 4.33.1 distribution. Their logs, source and object digests, exact commands, exit statuses, and printed axiom lists are archived beside the sources. Each invocation used one compiler thread and treated warnings as errors.

* `QuarterDimension.lean` proves the sharp finite geometric-series estimate and an explicit positive lower bound for the number of sites remaining after lists of residue classes are removed. The initial stock inequality and the per-group capacity are explicit hypotheses. [Analytic sieve inputs](../SubcriticalPrimeSupports.md)
* `RichardsInterval.lean` proves that one class, (p+1)/4, at each prime congruent to 3 modulo 4 up to 4N covers all of 1 through N. Its primality predicate spells out p≥2 and excludes a factorization into integers both at least 2. [Richards's construction](https://doi.org/10.1016/0001-8708(82)90051-2)
* `ErasedRowsCore.lean` produces one reserve assignment that preserves a finite cover for every later choice of the erased rows.

The exact Erdős 687(i) growth rate for the unrestricted set of primes remains open.
