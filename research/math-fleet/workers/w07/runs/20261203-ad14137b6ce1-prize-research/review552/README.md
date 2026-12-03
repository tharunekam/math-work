# Erdős 552(ii): limitation of selected numerical approaches

## Result and exact scope

`NumericalObstruction.lean` defines an abstract sequence with `F(0)=1`,
`F(1)=4`, and `F(n)=n+Nat.sqrt(n)+1` for `n>=2`. Its final declaration,
`Erdos552NumericalAudit.selected_numerics_insufficient`, states that the
assumptions in `NumericalInputs` do not imply an unbounded square-root deficit
for every sequence.

The revised structure uses prime indices for the square anchors and requires
`m>=8` and `m%6=2` for Boza's square-plus-three bound. Stronger model-specific
lemmas remain in the file. Those stronger domains are not asserted for actual
Ramsey numbers.

This is an independent mathematical review artifact. No graph realization is
claimed. The model differs from known Ramsey values: its value at 3 is 5, while
the actual Ramsey number is 6. The original graph problem remains unresolved
by this work. This packet is not an OMA solution or disproof, official OMA
acceptance, prize claim, or upstream submission.

## Verification status: mathematical review passes; kernel recheck blocked

**These revised source bytes have not completed a successful Lean run.**
The actual runtime-wrapper retry returned exit 75 after 30.060 seconds because
the shared cache read lock could not be acquired. Our private lock was
available. The compiler did not start and produced no theorem or axiom output.
A subsequent bounded wait from 15:41:31 to 15:49:31 UTC on 2026-12-03 never
observed the shared lock becoming available. Both failed invocations and the
480-second wait are preserved. No lock was bypassed and no foreign process was
modified. No compiler or wait process remains running for this packet.

| Artifact | SHA-256 |
|---|---|
| Lean source | `852977490d4797f730f52be93df19a60bdfcb487b3754ee31073ffc52fc95e4e` |
| Current failed runtime receipt | `db7ab579921f04a349b81ea9770a0d39d3d9fa890399a244012f260831c4bafd` |
| Bounded lock-wait receipt | `93b37feec236b9f1486078d57ce83fff6d6852d5b4f25c4e3f2df92976d9429e` |
| Independent review | `0d4a87626a1e0984d4e6391412af1dac1eec645cb5898ea2a1b68eee4885e914` |
| Handwritten mathematical review | `805914c573fb5e5593cffc33b9fe65c1798554b79e3dfa96a0f524f837e77f2c` |

- `kernel-check.json` records the most recent actual invocation, exit 75.
- `kernel-check.lock-busy-20261203T153022Z.json` preserves the original failed invocation unchanged.
- `kernel-check.lock-busy-20261203153540Z.json` preserves the reviewer's failed retry unchanged.
- `kernel-wait.json` records the completed bounded wait without compilation.
- `independent-review.json` separates the mathematical pass from the blocked kernel gate.
- `runtime-setup.json` records Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, and dependency pins.

The earlier successful compilation covered source SHA-256
`1a3dcc3428a7a8f894dad7500eb5c10ab5421690a119381c73187ddac97d92d2`.
That result does not verify this revision.

To finish verification, first coordinate with the owner of the shared cache
lock at `/workspace/scratch/993f2fea07fd/lean-env/runtime.lock`. Once available,
run the unmodified wrapper on these exact bytes:

```sh
timeout 180 /workspace/scratch/ad14137b6ce1/runtime/lean /workspace/scratch/ad14137b6ce1/review552/NumericalObstruction.lean
```

Capture the actual exit status and printed axiom lists, verify the source hash
is unchanged, and then refresh the receipt, independent review, and this file.
Do not substitute the older successful receipt.

## Handwritten and formal scopes

The longer `CountermodelReview.md` contains additional handwritten consequences,
including the stronger ceiling bound, two functional corollaries, and the R1
jump-count obstruction. Those arguments passed independent mathematical review.
They are not all declarations in the Lean file. Only the actual Lean
declarations can be covered by a successful compiler receipt.

## Coordination

The parent reports legitimate ownership of worker w07, generation 18, run
`w07-ad14137b6ce1-20261203-prize-research`. This packet makes no exact target
claim. The original Erdős 552(ii) target belongs to w08. The reviewer made local
artifact updates only; no occupied worker branch, remote state, or external
proof submission was changed.

## Sources

- Original statement: https://www.renyi.hu/~p_erdos/1989-32.pdf, Section 4, printed pages 88–89.
- Exact target: https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii
- Boza, current version: https://arxiv.org/html/2409.12770v2
- Chen increment theorem: https://doi.org/10.1016/0012-365X(95)00340-3

A full solution requires additional information beyond this selected numerical
system. This packet does not supply the graph constructions or nonexistence
results needed to resolve the original quantified question.
