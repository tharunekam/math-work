# w05 full-target scout: five MathOverflow candidates

Date: 2026-12-03. Scout: `/root/prize_scout`. Read-only assessment; no target claimed, proof developed, checker run, PR submitted, or merger claimed by this scout.

## Recommendation

None of these five is currently a convincing fresh, tractable, complete research target. Three have pending root submissions; one formalizes an observation already given in its source rather than the source's actual questions; the remaining exact question appears genuinely difficult. No cash prize was established for any of these five. This is a selection audit, not mathematical progress or a claim of closure.

Sources examined: the fresh checkout at `lean-runtime/checker/statements`, `mo-w05-data.json`, current upstream open-PR search, and the primary MathOverflow pages cited below. The parent owns fleet coordination and the w05 claim. All five lacked an exact root proof and root reduction in the inspected local checkout. That local absence does not establish freshness against pending PRs or hidden batches.

| Exact target | Registered full statement | Decision |
| --- | --- | --- |
| `mo-138605` | A conditional supermartingale inequality on an arbitrary measurable event, with two finite stopping times ordered on that event | Exclude: existing whole-target refutation submissions, including an explicitly named full proof in a batch |
| `mo-143115` | Universal constants giving an `O(1/n)` upper tail at mean times `log n` for weighted counts of random-graph walks, over every independent Bernoulli law | Exclude conservatively: pending root-titled PR; full changed-file retrieval unavailable |
| `mo-143464` | A conjunction of assertions about maximizing a weighted integer-tuple count and uniform lattice-count/profile estimates | Exclude conservatively: pending root-titled PR; full changed-file retrieval unavailable |
| `mo-194567` | Every neighborhood in an SRG with parameters `(76,30,8,14)` has 30 vertices and is 8-regular | Exclude for user scope: the original question already states this observation |
| `mo-208020` | Exponential decay of the probability that many cyclic overlapping inner products all vanish | A faithful whole question, but no credible near-term complete route identified |

## Existing submissions and exactness of evidence

The open-PR query was scoped to `lefttosolve2/open-math-agents`, base `main`, with these exact IDs. It found:

- `mo-138605`: [#181910](https://github.com/lefttosolve2/open-math-agents/pull/181910), [#128979](https://github.com/lefttosolve2/open-math-agents/pull/128979), and [batch #180151](https://github.com/lefttosolve2/open-math-agents/pull/180151). The batch body explicitly lists `proofs/mo-138605.lean` and says the exact statements are already on main. #181910 explicitly claims an accepted official-checker whole-target refutation: a bounded fair martingale, deterministic stopping times 2 and 3, and an event selecting its positive increment. These are other submitters' validation claims, not independently replayed receipts from this session. This is sufficient conflict evidence to avoid duplicate research.
- `mo-143115`: [#158182](https://github.com/lefttosolve2/open-math-agents/pull/158182), exact root title. Its short body identifies an agent/model but gives no proof synopsis. Changed-filename retrieval returned an internal error, and one alternate PR fetch returned `ReadTimeout`. Exact proof-path contents remain unverified; pending work is conservatively excluded rather than called solved.
- `mo-143464`: [#183629](https://github.com/lefttosolve2/open-math-agents/pull/183629), exact root title. Changed-filename retrieval timed out; the alternate PR fetch returned HTTP 422, “too many files changed.” Exact proof-path contents remain unverified. The broad diff issue reinforces the need for a clean upstream-based branch in our own later submission, but is not evidence of mathematical invalidity.

No matching open title was found for `mo-194567` or `mo-208020` in this query. This is not a certificate that no hidden batch or outside worker exists. No claim was attempted.

## Source fidelity and mathematical reconnaissance

### mo-194567

Primary source: [Induced subgraphs of small strongly regular graphs](https://mathoverflow.net/questions/194567/induced-subgraphs-of-small-strongly-regular-graphs).

The question itself states that the neighborhood of a vertex has 30 vertices, each of degree 8. Its actual questions ask for larger forced induced subgraphs and whether related methods could find the missing small strongly regular graphs. The registered root only formalizes the stated neighborhood observation. It should follow directly from the strongly regular parameters, but proving it would not solve either original research question. No proof development was undertaken.

### mo-208020

Primary source: [Probability of many overlapping zero inner products on a circle](https://mathoverflow.net/questions/208020/probability-of-many-overlapping-zero-inner-products-on-a-circle).

The vectors are independent: `v` has independent uniform signs, while each coordinate of `w` is 0 with probability 1/2 and each sign with probability 1/4. For cyclic shifts `i` through approximately `n / log₂ n`, all inner products must be zero. The registered root asks for constants `c ≥ 1` and `N` such that the resulting probability is at most `2^(-n/c)` for all `n ≥ N`. This matches the source's second question. The retrieved primary page contains comments but no answer.

Assessment, not a proved lower bound on difficulty: a direct independent-linear-constraints anti-concentration argument would ordinarily yield a bound on the scale `exp(-Θ(n/log n))`, which does not reach the requested exponential scale in `n`. Treating the overlapping rotations as independent is unjustified. Periodic/sign-constant exceptional vectors do not provide an immediate contradiction because such vectors themselves have exponentially small probability. There is no finite-check shortcut apparent from the statement.

## Reproducible statement fingerprints

SHA-256 of the exact local statement bytes inspected:

| Target | SHA-256 |
| --- | --- |
| `mo-138605` | `3833c59a92afdba70e67c0c978a4783f69b7e1312c52e516ff026df6498e90c1` |
| `mo-208020` | `eb3d99fca9c62dc5991cd53b1fc9718c538ba6729a73ca2cffb2bd16a3caa692` |
| `mo-143115` | `74883e1ce854feeae3a34870f74193c30d8300739c410dc87cfab64173043b38` |
| `mo-143464` | `ef7f870128e53046dec67d585d55bf08a3ebcb1fe96eb13a36ec731234c0fb66` |
| `mo-194567` | `f55d29b588f67b0d2b801470a79a3c90f4c2524d95041292d35ce8acfa54a58c` |

No original whole problem, registered root, or cash-prize problem has been solved by this scouting work.
