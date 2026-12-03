# Finite H1 certificate refactor

The original proof, its prime table, and its witness table were authored by joaonevess in closed upstream PR #148823. The merged reduction from PR #140226 supplies the imported H1. This draft adapts the certificate evaluation and preserves the original mathematics. It contains a plain source comment crediting the original PR.

## Source changes

The original has twenty primality/gap certificates and twenty witness certificates. Each theorem discharges a bounded universal proposition in one kernel decision. Indices run from 0 through 2999 for adjacent primes and from 4 through 3000 for witnesses. Each group has 150 items, except the final witness group, which has 147.

The refactor splits each certificate into ten proof-valued definitions, with 15 items each except the final witness definition, which has 12. The original addresses, the prime and witness predicates, the underlying lists, the mathematics connecting the predicates to H1, and the final theorem are copied verbatim. In particular, 150 remains the quotient and remainder divisor for both storage layouts. Each original certificate theorem retains its name and complete proposition.

One general Lean lemma, joinChunks, proves that adjacent bounded universal claims about a predicate compose. Its proof splits on whether the offset lies before the boundary and subtracts the boundary for the right branch. Each original group applies this lemma in a balanced tree with the 10 certified leaves. Joining uses previously declared facts and arithmetic on their interval endpoints.

The 4.33.1 Lean source dispatches a single declaration to asynchronous theorem elaboration only when view.kind.isTheorem and the other conditions hold (Lean/Elab/MutualDef.lean near line 1237). A proof-valued def takes the synchronous elaboration path. The same version's kernel mode of decide constructs and checks an auxiliary lemma with asynchronous checking disabled within that call (Lean/Elab/Tactic/Decide.lean near line 117). The refactor serializes these costly elaboration steps without compiler settings. Smaller bounded universal instances also reduce the maximum depth of Nat.decidableBallLT from 150 to 15 for each decision. A change in peak memory, elapsed time, or the eventual verdict remains a hypothesis until measured.

## Focused pilot

A242HighestPilot.lean contains the original Boolean definitions and all table data. It tests two independent declarations from the full source. Their 15-item intervals maximize a simple static score across all 200 leaves in each family. The adjacent-prime score counts potential pB remainder operations and the sequence of candidate divisors cB searches before discovering a composite divisor. The witness score counts both pB remainder checks and the two final modular witness checks. This estimate omits data lookup, kernel sharing, elaboration, and other overhead.

| Pilot declaration in namespace A9F242879 | Inclusive indices | Estimated remainder operations |
| --- | --- | ---: |
| okc18_from2715 | 2715–2729 | 6510 |
| tk19_from2929 | 2929–2943 | 2183 |

Each pilot type is exactly the type of its namesake in the full file. A whole-file success alone would leave the assembly lemma and H1 untested. The root checker operator owns all Lean runs and axiom audits.

## Reproducibility and checks

Running generate.py with Python 3.10 or later reads the frozen original from ../a242879-check/proofs/oeis-a242879.R1.H1.lean relative to this directory. It requires the original SHA-256 listed in manifest.json and reconstructs the full source, the pilot and the manifest. Regeneration into a separate temporary output directory matched each file byte-for-byte.

The unmodified stock static gate tools/lint.py accepted the full 129,667-byte source with the correct import, target and declaration, with no errors. See stock-lint.json. The posted candidate remains below the 524,288-byte cap. The static gate and Python source comparisons do not certify Lean kernel checking or the axiom report.
