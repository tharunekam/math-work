# Exact cross-hole counter network: minimal parser repair V2

This packet prepares **11 uncompiled Lean theorems** for one concrete counter
network. The proposed final theorem states that satisfying the exact saved
903-clause block forces its 69 boundary bits to sum to 3. The global weighted
identity is derived from the actual gate equations; it is not a hypothesis.

The imported `SignedGateAssembly35Review` source already passed its genuine
hosted run **47267141299**, at commit
`a78be2d1a88df4fb667b658f2b2dcf30b2e5360e`. That run accepted five modules and
54 axiom reports. Its exact receipt and artifact-integrity record are included.
This packet does not extend that acceptance to the new source.

## Actual failure and exact repair

Hosted V1 run **47276293475** checked commit
`f1880e92b3cf549c1e68fd2dd20cb25f9625646b` and failed. Five dependency modules
passed all 54 reports. WeightedNetwork exited 1 after about 19.017 seconds, with
all recorded cgroup memory-event counters zero. The first compiler error was
`unexpected token variable` at the `bitValue` binder on line 19. The receipt
contains three parse errors, 97 unknown-`bitValue` cascades, and the message
that the maximum of 100 errors was reached: 101 recorded entries in total.

V2 changes exactly two identifier tokens: the `bitValue` binder `variable` and
its bound occurrence become `idx`. Every other Lean source byte is unchanged,
including all 11 theorem statements and bodies, 66 gates, 903 clauses, frontier
data, and output units. The generator makes the same two-token correction.
`source.diff`, `REPAIR.json`, and the exact failed receipt record this change.
No later proof-body success is inferred from the failed run.

The revised source is **uncompiled**. Independent closing review and an actual
new hosted run are still required. There is no changed resource bound, theorem
inventory, finite data, arithmetic tactic, or evaluation mode.

## Exact instance

| Item | Saved value |
|---|---|
| Network | `cross_exact_three`, network index 0 |
| Boundary occurrences | 69 positive literals, IDs 1082 through 1150 |
| Gates | 66: 62 full adders and 4 half adders |
| Fresh auxiliary IDs | 9151 through 9282 |
| Gate clauses | 896, one-based base-CNF rows 60494 through 61389 |
| Target units | 7, rows 61390 through 61396 |
| Complete selected block | 903 clauses, all literals and rows retained in order |
| Output bits, low to high | 9217, 9251, 9267, 9275, 9279, 9281, 9282 |
| Output weights | 1, 2, 4, 8, 16, 32, 64 |
| Exact target | 3 |

The source formula has SHA-256
`b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906`.
Reconstructing its first 75,228 rows with the canonical base header gives
`b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de`.
The selected 903 rows are taken from that exact prefix. Each gate's actual row
range must match its signed substitution into the frozen half/full-adder schema.
No simplification, deduplication, reordering, or sampled assignment is used.

## Proof construction

`WeightedNetwork35Review.lean` stores the actual gates in their six successive
levels. Every gate relation is obtained from the already checked signed-gate
arithmetic. The six level lemmas explicitly instantiate those relations and use
`omega` for the resulting linear equations over natural numbers.

| Level | Input occurrences | Gates | Sum output | Carry occurrences |
|---:|---:|---:|---:|---:|
| 0 | 69 | 34 | 9217 | 34 |
| 1 | 34 | 17 | 9251 | 17 |
| 2 | 17 | 8 | 9267 | 8 |
| 3 | 8 | 4 | 9275 | 4 |
| 4 | 4 | 2 | 9279 | 2 |
| 5 | 2 | 1 | 9281 | 1 |

At each level, the input total equals the sum-output bit plus twice the total
of the carry occurrences. Rewriting these six equations gives the seven output
weights above. The final carry is variable 9282.

The source then proposes a closed clause-list equality, using ordinary
`decide +kernel`, between the literal 903-clause formula and the conjunction of
the 66 instantiated gates with the seven saved units. The units fix the first
two output bits to true and the remaining five to false. Consequently, the
weighted output is 3, which supplies `cross_exact_three`:

```lean
theorem cross_exact_three (assign : ℕ → Bool)
    (satisfied : crossFormula.eval assign = true) : crossInput0 assign = 3
```

Here `crossInput0` is the explicit sum of the 69 boundary-bit values. The source
uses the checked signed-literal interpretation throughout. This selected
network has positive inputs; it does not claim results for the other signed
networks. No injectivity assumption on a literal substitution is introduced.

## Review and execution status

`SOURCE_REVIEW.json` records the author's exact-delta review of V2. The
earlier independent source-shape review is preserved under `reference/`; it
missed the invalid binder spelling. V2 preserves the reviewed theorem bodies
but makes no new independent-review or compilation claim.

Actual elaboration and resource behavior after this parser repair remain
unmeasured. With the five checked dependencies, a subsequent hosted request
would retain **six modules and 65 reports**.

## Reproduction

From the accompanying workspace, run:

```sh
python -B c3333-weighted-network-review-v2/verify_static.py --check-only --check-manifest
```

The checker regenerates the expected text and data in memory from the pinned
source files, compares every generated byte, independently parses the literal
Lean gates and clauses, verifies the theorem/report inventory and source policy,
and checks the exact final manifest. It also confirms that all pinned inputs
remain unchanged. Filesystem mutations, subprocesses, and network access are
blocked during the check. This process performs no Lean or SAT execution.

`prepare_cross_network.py` is the deterministic generator used for the initial
preparation. Its write entry point refuses to overwrite a sealed packet; the
check-only reader calls only its pure preparation functions. Original source
artifacts remain at the paths recorded in `PREPARATION.json`. No large binary
artifact is copied into this packet.

## Remaining obligations

Actual Lean compilation and the axiom audit are still required for these 11
theorems. The packet proves no constructive auxiliary extension, no physical
meaning for the boundary variables, and no result for the other 20 counter
networks. Physical interpretation of the full strengthened CNF, the complete
kernel certificate connection, and the other 39 budget orbits remain separate.

The full A214294 target, its official-check status, publication readiness, and
target lease are unchanged.
