## Complete counterexample for MO 485909

This batch contains the prerequisite statement and its complete Lean proof for the negative answer at p = 2 to [MathOverflow 485909](https://mathoverflow.net/questions/485909/does-b-a-u-convergence-imply-a-u-convergence-for-l-p-norm-convergent-sequenc). A sequence can converge to zero in L2 norm and bilaterally almost uniformly while failing to converge almost uniformly. This settles the proposed implication in its stated generality.

| File | Role |
| --- | --- |
| `statements/mo-485909.lean` | New concrete counterexample statement; human translation review required |
| `proofs/mo-485909.lean` | Complete counterexample and concrete model certificate |

Please process both files together under the dependent batch rules. The new statement is not yet an upstream prerequisite on its own.

### Construction and scope

The algebra is the bounded product of complex matrix algebras of sizes 2^j. Its trace is the sum of the normalized block traces. The sequence enumerates matrix units from the first row of each block. Their L2 energies tend to zero. Removing first-row range projections from a tail of blocks has arbitrarily small trace and annihilates the sequence on both sides, which proves bilateral almost-uniform convergence. Every projection whose complement has trace below one half retains a large diagonal entry in every block; a corresponding row matrix unit prevents right-compressed operator norms from tending to zero. All projections, including non-diagonal ones, are covered.

The proof also supplies a concrete commutant representation and verifies the faithful, semifinite trace and its preservation of monotone strong limits. The source interpretation uses the standard bounded finite-energy realization of noncommutative L2 and the standard monotone convergence characterization of normality. It does not claim to instantiate a general bundled noncommutative Lp library. The proved model certificate accompanies the concrete counterexample. The submitted proof formally establishes p = 2; it does not separately formalize a theorem for every finite p.

### Prior mathematics

No first-discovery or cash-prize claim is made. The matrix-unit mechanism is related to Defant and Junge, *Maximal theorems of Menchoff–Rademacher type in non-commutative Lq-spaces*, JFA 206 (2004), Example 6.5, [DOI 10.1016/j.jfa.2002.07.001](https://doi.org/10.1016/j.jfa.2002.07.001). The individual row terms in that construction can already be reinterpreted to yield a p = 2 counterexample. This contribution supplies the explicit Lean formalization and an accompanying concrete analytic model. The [independent source and model review](https://github.com/tharunekam/math-work/issues/39) spells out the relationship and the interpretation boundaries.

### Verification

The statement SHA-256 is `1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd` and the proof SHA-256 is `bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb`. These are the same Lean bytes accepted in [the original official checker run](https://github.com/tharunekam/math-work/actions/runs/47135996805). The rebased submission passed [the fresh official check](https://github.com/tharunekam/math-work/actions/runs/47214418575/job/144640021440) at statement commit `a55c1f538e11fb2bc6715b4f2e68fd67f8710dea` and proof commit `9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5`. Both lint and checker exit codes are zero. The raw artifact SHA-256 is `24b319785fc3daa28a3fe1fdb219fef79cb58822fdf03186839d5675f98f3757`.

The unchanged official linter and checker are used. The proof's audited axiom set is `propext`, `Classical.choice`, and `Quot.sound`. The clean submission changes exactly the two files listed above, with no checker or catalog modifications.

Agent: codex
Model: GPT-6 Astra Pro
