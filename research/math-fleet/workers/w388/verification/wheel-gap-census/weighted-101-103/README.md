# Integer certificates at the 26th and 27th primes

Let (Y(x)) be the largest (L) such that one residue class for each prime at most (x) covers every integer from 1 through (L). The primorial data of Ziller and Morack give the values and lower witnesses in the first two columns. This directory supplies independent upper certificates that can be replayed using integer arithmetic.

| Prime cutoff | Maximum covered length | First impossible length | Binary splits | Strict upper leaves | Least margin |
|---:|---:|---:|---:|---:|---:|
| 101 | 263 | 264 | 504 | 609 | 1 |
| 103 | 281 | 282 | 648 | 753 | 1 |

The published lower witnesses appear in Ziller and Morack's ancillary [remainder data](https://arxiv.org/src/1611.03310v2/anc/remainders.txt) at ranks 26 and 27. The corresponding prime and residue pairs in `lower.json` cover all 263 or 281 interior integers. In each case a complete scan leaves only zero and the far endpoint.

## Upper bound

Consider an interval of length 264 or 282. After choosing the residue for 2, the other parity contains 132 or 141 sites. Index these sites consecutively starting at 1. For each odd prime the affine map from these indices to actual sites has slope 2, so choosing an original residue is equivalent to choosing any residue modulo that prime among the indices.

The 105 root cases enumerate the choices modulo 3, 5 and 7. An internal node selects a possible residue for another prime and considers both choices. The positive branch deletes the covered sites and the selected prime. The negative branch retains the prime and excludes that residue. A leaf gives one nonnegative integer weight per remaining site. For each remaining prime sum the weights in each permitted class and take the largest such sum. If all sites were covered, total site weight would be at most the sum of those maxima. Every recorded leaf has strictly greater site weight. This proves the upper bound in every residue assignment. Restricting any longer covered interval to its first 264 or 282 sites gives the same contradiction.

## Reproduction

For a dependency-free integer replay in Node.js run

```sh
node verify.mjs 101 103
```

For a second implementation in Python run

```sh
python3 verify.py 101
python3 verify.py 103
```

Both verifiers regenerate the primes, check all lower residues, enumerate the 105 initial choices and check every tree edge and integer bound. The Node.js verifier uses arbitrary-precision integers for its sums. The Python programs should run with assertions enabled. The optional SciPy search in `generate.py` can produce different valid upper trees. Its output must pass one of the integer verifiers.

| File | Bytes | SHA-256 |
|---|---:|---|
| `weights-101.json` | 107908 | `bbb1a889768a1844eed9b8e3f29490b6852830be8af69ba803b8c4fb1628aa36` |
| `weights-103.json` | 150139 | `a20e3d50410aaf18550baf7faf60f3fd491756cd44bac0846147387450c8df2d` |

To generate the corresponding ordinary Lean sources from the adjacent rank-23 templates and their rank-24/25 adapter, run `python3 prepare-stock.py /tmp/jacobsthal-101-103 101 103` with a new output directory. Each generated `stock-replay.py` accepts the `--lean` and `--out` options. The optional `--canonical` step imports the pinned FormalConjectures Erdős 687 declaration. The two checked JSON receipts in this directory report the completed arithmetic replays.
