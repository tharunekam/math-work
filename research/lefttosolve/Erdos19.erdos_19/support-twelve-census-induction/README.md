# Complete geometric census through four large lines

The theorem `E19CensusFirst4.covers` gives an isomorphic canonical representative for every duplicate-free family of at most four legal large lines on twelve vertices. Each line has three, four or five points, two lines meet in at most one point, and the total loss is at most 23. A line with $s$ points contributes $\binom{s}{2}-1$ to that loss. The input lists the lines in nondecreasing size as they are added. The isomorphism preserves every incidence and fixes point indices at and above twelve.

| Lines after extension | Parent representatives | Resulting representatives | Checked extension witnesses |
| --- | ---: | ---: | ---: |
| 1 | 1 | 3 | 3 |
| 2 | 3 | 12 | 12 |
| 3 | 12 | 56 | 75 |
| 4 | 56 | 223 | 418 |

The central argument in `E19CensusInduction.represented` works at any depth with verified transition tables. Line size, line-size multiplicity and the loss budget are invariant under a point permutation. This allows an extension of an arbitrary original family to be checked on the current representative. The finite checks then prove that at least one listed row order reconstructs a representative in the next layer. This proves coverage without assuming that the enumerator's search is correct.

The search reproduces W632's original enumeration from commit `7c499766b74a85b101ebc8b91b2814e5f46810c7`, Git blob `142afa1a4321b48c4c8416ea3bedc087cf9ecc78`. The extractor checks that blob before recording the row permutations. Lean evaluates the finite witnesses in the kernel. The final theorem depends on `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the proof

Use the Linux Lean 4.33.1 release from compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.9 or later, and Node.js. From this directory run the following command with the path to that compiler and a new output directory.

```sh
python sources/replay-census-closure.py /path/to/lean-4.33.1-linux/bin/lean sources evidence --depth 4 --source-commit 65e2d1c718a1a2668b49cd9da49aab4afbaeb559
```

The archive includes the exact 103 Lean files, the compiler version, commands, stdout, stderr, exit codes and a SHA-256 manifest. The 18 structural modules rebuilt in a fresh directory produced byte-for-byte the same Lean objects used for the 85 generated checks. The archive records both hashes for every structural object. The 103 modules produced 130 axiom reports. The open Erdős 19 problem also requires a coloring argument and coverage beyond these four geometric layers.

## Finite depth bound

The companion `sources/E19CensusBound.lean` derives the exact loss $2r+3q+7f$, where $r$ counts all large lines, $q$ counts four-point lines and $f$ counts five-point lines. It follows that every legal family has at most eleven large lines. The theorem `E19CensusBound.complete` reduces unrestricted coverage to eleven certified geometric transitions. The first four are discharged here. The companion file has its own four-declaration receipt.

## Families in arbitrary row order

The checked theorem `E19UnorderedFour.covers` covers every family satisfying the geometry and loss conditions above in any input order. `E19CensusOrder.arrange` sorts the lines by cardinality and proves that both the permutation and the sorted legality certificate describe the original family. `E19CensusOrder.of_legal` transports the checked catalogue representative back to the original row order. The same transport applies to later finite layers.

After the four-layer replay finishes, run the following command against its compiled evidence directory. The order extension checks all ten declarations in the bound, ordering and final coverage modules, with warnings treated as errors.

```sh
python sources/replay-order.py /path/to/lean-4.33.1-linux/bin/lean sources evidence
```
