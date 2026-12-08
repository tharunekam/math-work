# Compact fixed-offset certificate

Let \(n\equiv1783397\pmod{3129357}\) and \(n\equiv7\pmod8\). For each pair of nonnegative exponents \(b,d\), choose one of the three offsets below. If \(n=S+t\) and \(0\le t<14818\), the corresponding Lean theorem produces \(x,y\in\mathbb N\) with \(t=x^2+y^2\).

| Offset \(S\) | Lean declaration |
| --- | --- |
| \(9^b+25^d\) | `SunOptimalPure.complete_pair` |
| \(4\cdot9^b+25^d\) | `SunOptimalFirstEven.complete_pair` |
| \(9^b+4\cdot25^d\) | `SunOptimalSecondEven.complete_pair` |

Both congruences on \(n\) and the strict upper bound on the actual difference \(t=n-S\) are hypotheses of each result. The conclusions apply to the selected offset. Establishing that a suitable offset exists for every input is a separate step.

The sources in `lemmas/` form a self-contained project using Lean's standard library. `SunOptimalWindow` checks a finite sequence of entries encoded in natural numbers. An entry gives either a pair of squares with the required sum or a modular obstruction to that offset and gap coexisting. The shape modules prove these checks on blocks of gaps and assemble them into the three declarations above.

## Reproduce

With Python 3.9 or later and stock Lean 4.33.1 installed, enter this directory and run:

```sh
python3 replay.py --output replay.json
```

The script checks the compiler commit, checks the source hashes against `receipt.json`, and copies the source files to a fresh temporary project. It compiles with warnings treated as errors, runs `leanchecker` on every module, and checks the axiom output for each of the three terminal theorems. Its Lean search path contains the temporary project and the stock toolchain. The output file records commands, exit codes, compiler output, and source hashes. The historical run in `receipt.json` also records the compiler flags used on that host. Both the historical and the replay commands run serially.

These sources use Lean's `module` headers and are archived under their own project root. The older winning-window certificate and its generator have their own source tree.
