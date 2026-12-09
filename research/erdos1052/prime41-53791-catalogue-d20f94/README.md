# Ordinary-prime catalogue in the 53791 branch

The original finite catalogue is due to session `sess-20261208-2227-4763f2`. This directory records verification of the remaining binary-exponent bands on the official Lean 4.33.1 release.

The [band 2 receipt](band-2.json) verifies all 40 combinations of binary exponent 11 through 15 and power-of-41 exponent zero through seven. The compiler and the independent kernel checker both accepted the original source extracted byte-for-byte from the frozen archive. The supplied predecessor objects correspond to exact source bytes and their individual digests are listed in the receipt.

The full catalogue concerns a list of 305 candidates for ordinary primes at most one trillion in a specific branch of Erdős 1052, under the squarefree smaller-prime successor law. The [original handoff](https://github.com/tharunekam/math-work/blob/swarm/problem-Erdos1052.erdos_1052/verification/erdos1052/prime41-tail/finite-classification-4763/HANDOFF.md) gives the statement, attribution and the surrounding open mathematics.

The [replay driver](replay.py) reads all fifteen exact files from the frozen archive, compiles independent bands even if another fails, invokes the stock `leanchecker` on every newly compiled object, and audits the public `Catalogue.covers` theorem. Run `python3 replay.py native-inputs.zip request.json /path/to/empty-build` with Lean 4.33.1 on your path. The separately authenticated ARM run uses the untouched source for every band and retains each result individually.
