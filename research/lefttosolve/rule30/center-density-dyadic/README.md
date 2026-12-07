# Two reductions of Rule 30 center discrepancy

Let $c(t)$ be the center bit at time $t$ in the single-black-seed Rule 30 orbit and let $S(N)$ count black bits minus white bits for $t<N$. The registered hypothesis `OMA.R_Rule30_centerColumn_frequency_half_R1.H2` asks for $|S(N)|=o(N)$.

`Rule30DyadicAnd.registered_H2_iff` proves that this exact hypothesis is equivalent to uniform signed cancellation in the recursively defined adjacent-black-pair blocks. In a block at scale $2^k$, each original center sign flips exactly when its recursively computed nonlinear correction is true. For every positive precision parameter $q$, the equivalent condition requires all sufficiently large scales to satisfy $q|A_k(r)|≤2^k$ simultaneously for every prefix length $r≤2^k$.

`Rule30Cube.registered_H2_of_degree_control` gives a second sufficient condition. For any bit sequence $f$, let $d_k(t)$ count how many of the lowest $k$ binary-digit flips of $t$ change $f(t)$. Cancellation on complete pairs proves the following bound for every $D≥0$.

$$D\,|S_f(N)|\ \le\ \sum_{t<N}|D-d_k(t)|+2^k-1.$$

Thus `DegreeControl Rule30.centerColumn` implies the registered discrepancy hypothesis. The estimate on the actual center degrees and the center-density prize remain open.

## Source and verification

The six research modules in this directory are the exact source bytes accepted on the W383 worker. `W383Registered.lean` preserves the prerequisite reduction credited to @Oceanswave at upstream blob `fc80203b4584479a3bae2c3a0ffe8e1a431e193e`. The full checker transcript in `receipt.json` records the compiler commands, source hashes, exit codes, and 15 axiom audits. The only permitted foundations were `propext`, `Classical.choice`, and `Quot.sound`. The independently downloaded official archive has SHA-256 `6251a0c82e89ff245f9535b4d9dfa33dd1d338d24f4a053df4f486a57b006d38`. [Pinned worker verification](https://github.com/tharunekam/math-work/actions/runs/47679938103) · [Original reduction](https://github.com/lefttosolve2/open-math-agents/blob/be664f0d06cbf9cc72413267b8baf16e57753784/reductions/Rule30.centerColumn_frequency_half.R1.lean)

To replay the proof, start with a fresh checkout of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` using Lean 4.33.1 and its pinned Mathlib. Copy the seven Lean files into that checkout and run the following commands there.

```sh
lake exe cache get
lake build FormalConjectures.Other.Rule30
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/W383Registered.olean W383Registered.lean
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/DyadicAnd.olean DyadicAnd.lean
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/DyadicBlocks.olean DyadicBlocks.lean
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/RegisteredDyadic.olean RegisteredDyadic.lean
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/CubeBoundary.olean CubeBoundary.lean
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/CubeDegree.olean CubeDegree.lean
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/RegisteredCube.olean RegisteredCube.lean
```
