# Four marks above the integer square root

For each order from 100 through 1027, the table specifies an integer ruler with at most (m − 4)² as its largest mark. Its first mark is 1. Taking m = floor(sqrt(N)) + 4 covers every N from 9216 through 1048575 inclusive.

The 920 Bose rows use the published W91 prime-field phases at commit `efc9ee8a0ed9a62b872e402a3a81a144dfc70920`. The eight remaining orders use cyclic Singer lines. The new search enumerates powers of a cubic root over the indicated finite field, keeps the powers in a two-dimensional subspace, and checks that every nonzero modular difference occurs exactly once. A dilation, a cyclic interval and an integer translation give the reported ruler. The verifier independently reconstructs the coordinates in JavaScript, checks each unordered sum including the diagonal, checks every positive difference, and tests the capacity lower bound for every individual N.

The worksheet `EnvelopeBounds.lean` transfers concrete integer certificates to an interval for any gain. The full infinite Erdős 30 estimate remains open. The finite kernel receipt is tracked separately from the fast arithmetic replays.

Set PHASES to the predecessor's `lower/fifth-phases-65536.txt`. The previous gain-three prime search on this worker is `gain-three/search.cpp`.

```sh
python3 reproduce4.py "$PHASES" ../gain-three/search.cpp regenerated.csv
cmp regenerated.csv gain4.csv
node verify.mjs "$PHASES" cubics.csv gain4.csv
python3 positive_control.py
```
