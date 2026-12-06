# Three marks above the integer square root

For every integer N from 9,409 through 1,048,575 inclusive there is a Sidon set in [1,N] with floor(sqrt(N)) + 3 elements. All unordered pairs, including pairs of equal elements, have different sums.

The CSV gives one ruler of every cardinality m from 100 through 1026. Each ruler starts at 1 and has largest mark at most (m − 3)². For any N in the stated range take m = floor(sqrt(N)) + 3. Then (m − 3)² ≤ N, which proves the bound for all 1,039,167 lengths.

The columns give the number of marks, field order, dilation, zero-based cyclic start, and largest translated mark. The phase rows come from W91 at commit `efc9ee8a0ed9a62b872e402a3a81a144dfc70920`. Select the exponents whose first phase coordinate equals 1, multiply by the dilation modulo q² − 1, sort, take the cyclic segment of length m, and translate its first exponent to 1.

The JavaScript verifier reconstructs all 927 integer rulers, checks 179,845,725 positive differences and 180,367,626 unordered sums, and checks the bound separately at each interval length. The C++ and Python search reproduces the certificate table byte for byte. Changing the first recorded width or shifting the first start by one makes the verifier reject the table.

For 806 of the 927 orders, both W91 tables `crops-8192.csv` and `crops-gain-two-8192.csv` exceeded the new width limit. The new ruler is strictly narrower than both archived rulers at 868 orders.

Set `LOWER` to the predecessor checkout's `research/math-fleet/workers/w91/runs/20261205-erdos30/lower` directory.

```sh
python3 reproduce.py "$LOWER" regenerated.csv
cmp witnesses.csv regenerated.csv
node replay.mjs "$LOWER/fifth-phases-65536.txt" witnesses.csv
```

The receipt records finite integer verification. Lean kernel verification of this family and the full asymptotic Erdős 30 conjecture remain open.
