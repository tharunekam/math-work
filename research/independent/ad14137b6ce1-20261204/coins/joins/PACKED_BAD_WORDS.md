# Exact counts of signed-difference failures

For a budget b and width l, a row gives the number of integers 0≤d<2^l
with no exact representation d=P−N using at most b signed binary
powers on each side. Counts include leading-zero words. An actual terminal
positive power costs one positive term. For a center-difference proof,
a representation counted as available still needs the prescribed prefix,
power-chain, and room checks.

Write F(d)[p] for the smallest negative count in an exact expansion using
at most p positives, saturating at the distinguished infinity value b+1.
At parity zero cancel opposite unit terms and carry like unit terms, leaving
no unit term in a minimal expansion; division by two preserves both costs.
At odd parity exactly one uncancelled unit suffices. Its sign selects between
the expansions of n and n+1. Hence

    F(2n)=F(n),
    F(2n+1)[p]=min(F(n)[p−1], F(n+1)[p]+1, b+1),

with F(n)[−1]=b+1. F(0) is the all-zero array and F(1) has only its
zero-positive entry set to infinity. Four bits store each entry for b≤14,
so every array fits in a 64-bit word. If A=F(n), B=F(n+1), and C is
computed by the displayed recurrence, the two child states are (A,C) and
(C,B).

The C++ checker interns distinct states, materializes each pair of
outgoing edges just once, and propagates exact unsigned 128-bit word
counts. States reached at earlier widths are all still represented because
the words may have leading zeroes. A word is bad exactly when F(n)[b]>b.
Each completed row checks total word mass 2^l. Its JSON receipt is
committed atomically after the row is complete. The state and time caps
preserve already-completed widths on a bounded early exit.

All 120 requested widths completed for every budget 6 through 14.
At budgets 10,11,12,13,14, the final state counts are respectively
381112, 916061, 2137774, 4860292 and 10795509.
The independent Python comparison matched both the number of distinct
states and bad words on all 345 available reference rows across budgets
6 through 10. It also verified cross-budget monotonicity on all 1080 C++
rows and checked the source hashes. The reference only extends through
width 64 at budget 6, width 80 at budgets 7 through 9, and width 41 at
budget 10.

To reproduce one row collection, run from this directory, using any
temporary output path if preserving an existing receipt.

```bash
g++ -std=c++17 -O3 -Wall -Wextra -Werror packed_bad_words.cpp -o /tmp/packed_bad_words
python - <<'PY'
from hashlib import sha256
from pathlib import Path
import subprocess

source = Path('packed_bad_words.cpp')
signature = sha256(source.read_bytes()).hexdigest()
subprocess.run(['/tmp/packed_bad_words', '14', '120', '15000000', '300',
                '/tmp/packed-bad-budget-14.json', signature], check=True)
PY
python verify_packed_bad_words.py
```

The primary receipts are named `packed-bad-budget-6.json` through
`packed-bad-budget-14.json`. The cross-comparison is in
`packed-bad-crosscheck.json`.
