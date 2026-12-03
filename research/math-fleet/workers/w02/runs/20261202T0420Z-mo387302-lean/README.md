# A complete Lean disproof of the triangular matrix bound

For real skew-symmetric $A$ with spectral norm below one, the strictly lower $L$ and upper $U$ solving $L(I+A)+(I+A)U=I$ can have $\|L\|+\|U\|$ larger than any universal multiple of $\log n$. The Lean proof establishes the negation of the exact registered statement in dimensions $n=2\cdot2^{3k^2}$. The independent written construction gives a stronger growth rate along a different family. [MathOverflow question 387302](https://mathoverflow.net/questions/387302/stability-of-matrix-equation) · [Written proof](https://github.com/tharunekam/open-math-agents/blob/6d6df0b88fad0791ec9b868273e521a9b544ddea/research/math-fleet/workers/w02/runs/20261202T0405Z-mo387302/triangular-matrix-equation.pdf)

The unmodified project checker ran locally at the canonical commit below and returned **accepted** at 04:17:42 UTC on 2 December 2026, with exit code 0. Its exact-type guard and transitive axiom check passed. An independent isolated Lean compilation also passed two type guards, including one spelling out all the hypotheses and the three Euclidean operator norms. These records establish local verification. Canonical review, merge and site credit follow the project's separate public process. [Official verdict](official-check/verdict.json) · [Official run receipt](official-check/receipt.json) · [Independent review](independent-full-review.md)

| Item | Identity |
| --- | --- |
| Checker repository commit | [991d2fd66b0caef1b6b15f7a1b999abd31bd7412](https://github.com/lefttosolve2/open-math-agents/tree/991d2fd66b0caef1b6b15f7a1b999abd31bd7412) |
| Lean / mathlib | 4.33.1 / `0df444a360eaa60ab8c11dca51a86af692955474` |
| Verified theorem | `OMA.disproof : ¬ (type_of% @OMA.S_mo_387302.main)` |
| Frozen Lean proof | 79,798 bytes; SHA-256 `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13` |
| Proof Git blob | `b484307e75f0333c0fa455b5521ba1c58a18b105` |
| Kernel axioms | `propext`, `Classical.choice`, `Quot.sound` |

At 04:20:29 UTC, a clean submission commit added the frozen proof as its sole change to the canonical parent. Its immutable raw file was read back and compared byte-for-byte with the actual official checker input. [Commit binding](verification/commit-binding.json) · [Clean submission commit](https://github.com/tharunekam/open-math-agents/commit/093ea227def3252497f8b434ccbda53c6dfd5006)

The [standalone proof](proofs/mo-387302.lean) imports only the [registered statement](statements/mo-387302.lean). In a configured checkout of the pinned canonical repository, place these two files at their repository-relative paths and run the project command:

```sh
bash tools/check.sh proofs/mo-387302.lean verdict.json
```

The [formalization guide](formalization.md) explains the finite construction, the stronger written bound, and the modular maintenance sources. The [raw official inputs](official-check/current-inputs.json) identify the checker and catalog blobs used. The [official console log](official-check/full-check.log) is empty because the checker wrote its verdict to JSON. [Independent replay provenance](independent/receipt.json) · [Independent replay output](independent/replay.log) · [Exact guards](independent/Audit.lean) · [Standalone axiom audit](independent/standalone-axioms.log) · [File hashes](MANIFEST.json)
