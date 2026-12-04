# Independent check of the six-prefix verification window

An independent C++ implementation reproduced both complete lists of further offsets. It generated its own primes, computed the original wheel maxima from scratch, and read no Python source, reference table, or saved output as input.

| Bound on the endpoint | Wheel-only offsets | Further offsets | Including the six assumptions | Largest further offset | Distinct conditional maxima evaluated |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(10^{24}\) | 83,000 | 61,297 | 61,303 | 1,081,080 | 46,716 |
| \(2\cdot10^{24}\) | 93,764 | 68,423 | 68,429 | 1,081,080 | 51,245 |

The increasing lists encode each further offset as an ASCII decimal integer followed by one newline. Their SHA-256 digests match `conditioned-window-output.json` byte for byte:

```text
22981c35d73baa7985e424e114bdc02e2094208a1806134f84b8ea82f3b24fc5  offsets-1.txt
6cadfe5c1edcd53a6da12c9a26c30ca022ae84135030b88b9fd8ec9954dc331f  offsets-2.txt
```

## Independent calculation

The reference computes a Pareto table for the wheel-prime part and another table for its coprime part, then combines them by binary search. The C++ checker instead visits complete exponent patterns in one search for each gcd class and forbidden-prime set. Suppose \(p^c\Vert W\) and \(p^e\Vert g\). For \(e<c\), the exponent of \(p\) in the integer being optimized must equal \(e\), so its contributions to the integer and its divisor count are fixed at the outset. For \(e=c\), the exponent has lower bound \(c\). All remaining tested primes are either forbidden or freely usable. An integer with a given multiset of positive free exponents has minimum size when it uses the smallest admissible primes and assigns exponents in decreasing order. Swapping two inverted exponents cannot increase the integer and preserves its divisor count. This sorting respects the mandatory lower bounds: the mandatory primes come first in the remaining prime list and their lower exponents are nonincreasing. For each prefix of length \(i\), the original admissible pattern has at least \(i\) exponents meeting the \(i\)-th minimum. The sorted pattern therefore satisfies the same minima. The search enumerates all such patterns without the smooth/rough decomposition.

For each mask the direct checker confirms the product of the listed admissible primes already exceeds the limit. No feasible pattern needs more distinct prime positions than the list supplies. The largest intermediate multiplication inside the search is bounded by \(199\cdot2\cdot10^{24}<2^{128}\). The input bounds keep all arithmetic exact. The reference's rough list has the same product guard. Its Pareto filter removes an option only if another option costs no more and has at least the same divisor count. For each smooth part the empty rough part, of value and divisor count both one, is always available to the binary search.

## Scope and boundary cases

The six prerequisite shifts are \(D=\{1,2,3,4,6,12\}\). For each of them, \(q_d=n/d-1\ge30029\), \(q_d\equiv2\pmod3\) and \(\gcd(q_d,d)=1\). Since \(4\tau(d)>d+2\), a composite nonsquare \(q_d\) contradicts its budget. If \(k\equiv d\pmod p\) with \(17\le p\le97\), the prime \(p\) cannot divide \(n-k\), as it would then divide \(d q_d\). The reference uses Python's signed difference modulo \(p\); the independent checker compares the residues directly. These give identical results for \(k<d\), \(k=d\) and \(k>d\). A Lean version must use modular equality or integer subtraction, not a truncated natural subtraction in the test \(p\mid k-d\).

Only positive predecessors are covered, so offsets in the saved list are tested only when \(k<n\). The omitted zero predecessor passes. The enumerated maximum ranges over positive \(m\le X\) satisfying the gcd and forbidden-prime restrictions alone; it may occur at an integer for which \(m+k\) is outside the endpoint range or fails the initial budgets. The counts are sufficient verification sets. They do not count actual full endpoints, certify that the largest remaining offset is attainable by a six-budget survivor, or supply a Lean kernel check.

## Replay and file identity

The reference entry point takes an explicit path to the wheel table. When the packet keeps `conditioned_window.py`, `exact_window.json`, and `conditioned-window-output.json` in one directory, run `python3 conditioned_window.py exact_window.json`. There are no local Python module imports. If the table is in a different directory, pass that table's path as the positional argument. The independently compiled verifier needs no table. From the directory containing `conditioned-independent.cpp`, run:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -o conditioned-independent conditioned-independent.cpp
./conditioned-independent 1 offsets-1.txt
./conditioned-independent 2 offsets-2.txt
sha256sum offsets-1.txt offsets-2.txt
```

Both invocations exited zero with GCC 14.2.0. SHA-256 identities of the reviewed files:

```text
8931fa33116890c4d54ab68bebbb54b9824ed151dfb0e0791760f82f38ca279c  conditioned_window.py
05f294fb564327d8d9cccdeb47a38026b45ca9a33cc7e8d8c1193465d3965e58  exact_window.json
807a1fa144758ffe3e8724a0d7ff598dbca2bfa4e025a5c1987c62d4a63d750b  conditioned-window-output.json
d68773adb9ced604ade463671464d0871be17acf703a68f1f74592103d69e453  conditioned-window.md
9237f8a558da80a401c0274e638aa0cd6437c0488c8a045a11c0a8c314cc470c  conditioned-independent.cpp
```
