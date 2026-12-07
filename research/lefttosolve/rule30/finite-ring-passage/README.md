# White observation prefixes on finite Rule 30 rings

For a ring of n≥1 labeled binary sites, observe its origin for the first k ticks, including time zero. For 1≤k≤n, the exact number of initial rows producing an entirely white observation prefix is

$$2^{n-k}+[J(n)<k],$$

where J(n)=n/2 for even n and J(n)=2⌊(n+1)/4⌋+1 for odd n. In particular a white prefix has exactly its fair-coin count through time J(n)−1. The first excess consists of one complete labeled configuration.

The Lean declaration `Rule30RingCount.trajectory_white_count` in RingSpectrum.lean counts the full binary word tree using the genuine periodic two-color update at every integer site. RingPhysical.lean binds the finite time trace to David Condrey's western white-trace template. RingOverlap.lean classifies the glued eastern and western prescriptions. RingAggregate.lean sums all possible initial rows, including the white vacuum. The ordinary labeled-word encoding in RingLabels.lean also has an explicit decoder.

Run `python3 check.py` with Lean 4.33.1 on PATH. The receipt identifies every transitive source hash, expected audit line and compiler commit. The independent direct check `python3 ring_wait.py` exhausts every labeled initial configuration of each circumference from 1 through 18. The accompanying notes derive the hitting-time and biased-input formulas; the precise scope of each native result is its printed Lean signature.

The single-black-seed infinite-line center density problem remains open. The spatial white-trace template is due to David Condrey, *Finite Configurations Cannot Generate a Constant Trace in Rule 30*, arXiv:2609.09431.

## Complete first-hit distributions

All starting rows are labeled. Write [P] for 1 when P holds and 0 otherwise. A first hit at time h means the cell has the listed color at h and the opposite color at every earlier time. A never-hit count records rows whose marked cell stays the opposite color forever.

| Observation | First black | First white |
| --- | ---: | ---: |
| 0≤h<n | 2^(n−1−h)−[h=J(n)] | 2^(n−1−h) |
| h=n | [n is odd and n≥5] | [n is odd] |
| finite h>n | 0 | 0 |
| never hit | 1+[n is even] | [n is even] |

The two finite distributions are the Lean theorems `all_first_black_counts` in RingFullSpectrum.lean and `all_first_white_counts` in RingWhiteHits.lean. RingNever.lean proves both infinite-time counts using the same physical ring dynamics. The finite census in ring_wait.py independently includes both colors and the never-hit cases. Additional experiments in ring_biased.py independently check the fixed-population count presented in the worker's fixed-weight calculation on all 262,142 labeled rings of lengths 1 to 17.

The 24-module fresh dependency replay checks 62 declaration audits. The compiler is Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The file native.stdout records the complete module-by-module output.
