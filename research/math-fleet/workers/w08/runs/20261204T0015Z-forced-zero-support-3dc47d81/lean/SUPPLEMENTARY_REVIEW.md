# Independent review of the shifts, registered-cost bridge and sharpness example

**Decision.** I approve the three source revisions identified below for the W08 deterministic forced-zero matching estimate. I authored `ForcedZeroMatching.lean`. The three modules reviewed here were written by another contributor. The independent review of my main module is recorded in `INDEPENDENT_REVIEW.md`. This review covers the seven theorems listed below and the definition of their extremal board.

| Source | Bytes | SHA-256 |
| --- | ---: | --- |
| `ShiftAverage.lean` | 1,071 | `6fb1c3c63e841a0c4b63b1d7f9e7977b5e65603ca096798904f0da3b4220cd8a` |
| `RegisteredCostBridge.lean` | 1,276 | `c4bf057da443a05c3382874a2c62e764f10169ae3e2dab37b91c9ae4be12c2d6` |
| `ForcedZeroOptimal.lean` | 2,794 | `ab3cee5aa45e98f9613325aa5bf87d1463324dcad0055c0d6de58f6e666a0b66` |

## Mathematical and statement review

All seven names below are in the `ForcedZeroMatching` namespace.

| Theorem | Finding |
| --- | --- |
| `shiftSum` | The map adding a fixed element on `Fin M` is a bijection with inverse given by subtraction. Reindexing the sum by this explicit equivalence proves the equality for every real-valued function when `M` is nonzero, including `M = 1`. |
| `shiftAverage` | At each fixed row, the one-dimensional result removes the column shift. Applying it again to the function of row sums removes the row shift. The conclusion holds for independent shifts and distinct positive rectangle dimensions. |
| `minimum_eq_registeredCost` | An ordered matching consists of one row embedding and one column embedding on the same `Fin k`. Pairing or unpairing these embeddings preserves the cost sum. Reversing the equality witness in each direction proves equality of the two sets of costs, hence equality of their real infima even if both sets are empty. |
| `registeredCost_le_forcedZero` | Rewriting this exact registered infimum by the preceding equality gives the main theorem for a nonnegative array, a forced zero at row zero and column zero, and sizes `2 ≤ k ≤ n ≤ m`. Its sum includes a zero contribution at that position. |
| `extremalBoard_cost_lower` | `extremalBoard` assigns zero to column zero and one to every other entry. Injectivity of the column embedding makes a slot with column zero unique if it exists. The two branches give matching cost `k − 1` or `k`, establishing the claimed lower bound. |
| `extremalBoard_sum` | With `n > 0`, each row has one zero and `n − 1` unit entries. The statement correctly allows zero rows and the one-column case. |
| `minimum_extremalBoard` | In the stated size range the denominator `m(n − 1)` is positive. The general upper inequality therefore gives `k − 1` on this board. The canonical embeddings of the first `k` rows and columns give nonemptiness for the lower-infimum step, and the pointwise lower bound applies to every member. Equality in every admissible size proves that the general coefficient is optimal. |

For the statement comparison I computed the Git blob identifier of the 1,063-byte reference copy, obtaining `6979e5347712064105573b3ba33bb22e64e97e77`, with SHA-256 `57d864ceb55054f81c846e7d957925b4c8e19219d004b0e13e995eeef2cb9c63`. The body of `OMA.S_arxiv_2602_07563.minCost` occurs twice in the bridge after whitespace normalization. Each occurrence uses the same infimum, equality direction, pair of embeddings and index sum. The three modules import Mathlib or the finite-matching module. The reference statement's unfinished zero-free conjecture is outside their dependencies. [Registered source](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/statement.lean)

## Verification against the completed checker

I independently compared the three local source digests and byte counts with the runtime compile records in `run3-job.log` and its decoded receipt. Run `47251206068`, attempt 1, compiled all three revisions with exit 0 at commit `c1d6cb5194b1edb8b0090d14748cccecc0cb0c8e`. Each of the seven named theorems appears once in the actual runtime axiom output and has audit exit 0. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The 2,563 decoded receipt bytes equal `receipt.json` byte for byte and have SHA-256 `5490c7390208b2dc03bbce829d1c808c81da98a77925aca384384db3b7ba46fb`. [Completed checker job](https://github.com/tharunekam/math-work/actions/runs/47251206068/job/144767084230)
