# Two reproducible four-representation candidates

The exact registered count is computationally 4 at each of 84946903395355 and 474054960312427. Neither is a counterexample. No claim of a global record is made. The frozen source and its independent Python verifier reproduce the prior public five-prime-shift cases before the new search.

The certificates list every distinct eligible Fibonacci-plus-Catalan offset, together with a genuine proper divisor or a residual separately checked prime. The separate witnesses file enumerates the actual (s,t) index pairs, so offset collisions cannot silently replace the registered representation count. Root independently audited both full certificates and enumerated every index pair. Formal verification of the finite upper bound is the next step.

## Reproduction

From `search/milestone-four`:

```sh
g++ -std=c++20 -O3 -march=native exceptional_search.cpp -o exceptional_search
python3 verify_candidate.py test ./exceptional_search
python3 verify_candidate.py audit certificate-84946903395355.json
python3 verify_candidate.py audit certificate-474054960312427.json
./exceptional_search search 50000000000001 71000000000000 96000 70000 991 8
./exceptional_search search 71000000000001 200000000000000 96000 90000 503 8
./exceptional_search search 200000000000001 750000000000000 64000 80000 359 7
```

Python requires Sympy. The three frozen runs ranked 6,683,919 CRT-selected integers and tested 240,000 shortlisted integers, with counts clamped at the stated cutoffs in the histograms. These are selected searches, not exhaustive verification of the intervals. A zero-candidate search result would still require full independent enumeration and the original exact Lean checker.

The algorithm recomputes the eligible offsets for the upper search bound, enforces the true bound at each candidate, handles equality with a sieving prime, and prevents 64-bit CRT overflow. SHA256SUMS fixes every frozen input and raw output; the optimization tie-breaker is deterministic.

## Next search

Shared congruence constraints targeting the four surviving pairs must be evaluated against all newly eligible offsets at every new integer. Killing four old pairs alone is not a disproof.
