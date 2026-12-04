# Source review of the W08 finite matching estimate

**Mathematical verdict.** The two translated families prove the sharp bound for every \(2\le k\le n\le m\). The zero–one board attains it in every size. The bridge gives the same bound on the expression used by the existing W08 Wästlund project. Its full zero-free conjecture remains open. [W08 support PR 61](https://github.com/tharunekam/math-work/pull/61)

**Kernel result.** All four modules compiled and all nine declaration audits passed at commit `c1d6cb5194b1edb8b0090d14748cccecc0cb0c8e` in run `47251206068`, attempt 1, job `144767084230`. I independently extracted the unique runtime receipt from the log, decoded its 2,563 bytes, and reproduced its printed SHA-256, `5490c7390208b2dc03bbce829d1c808c81da98a77925aca384384db3b7ba46fb`. All four recorded byte counts and source hashes match the table below. Each compiler exit and each axiom-audit exit is zero. Each of the nine literal runtime axiom lines reports exactly `propext`, `Classical.choice` and `Quot.sound`. The receipt records `standalone_compile_and_axiom_checks_passed` for the auxiliary declarations. [Completed checker job](https://github.com/tharunekam/math-work/actions/runs/47251206068/job/144767084230)

The mathematical review also uses source inspection, a separate derivation of the counting identities, and finite enumeration. The reviewer supplied the shifts, bridge and extremizer modules and reviewed the main bound written by a different contributor.

## Source identities

| Module | Bytes | SHA-256 |
| --- | ---: | --- |
| `ShiftAverage.lean` | 1,071 | `6fb1c3c63e841a0c4b63b1d7f9e7977b5e65603ca096798904f0da3b4220cd8a` |
| `ForcedZeroMatching.lean` | 10,331 | `48bd6be9e6f36cea56d4ff8a307f5dcc1d4bf0e0b9742328b97df0698422f79c` |
| `RegisteredCostBridge.lean` | 1,276 | `c4bf057da443a05c3382874a2c62e764f10169ae3e2dab37b91c9ae4be12c2d6` |
| `ForcedZeroOptimal.lean` | 2,794 | `ab3cee5aa45e98f9613325aa5bf87d1463324dcad0055c0d6de58f6e666a0b66` |

`ShiftAverage` imports Mathlib. `ForcedZeroMatching` imports `ShiftAverage`. The bridge and optimality modules each import `ForcedZeroMatching`. The registered statement, whose final conjecture has a proof placeholder, is outside this import graph.

## The nine public theorems

Each declaration is in namespace `ForcedZeroMatching`.

| Declaration | Source-level check |
| --- | --- |
| `shiftSum` | The map \(a\mapsto a+i\) has inverse \(a\mapsto a-i\) on `Fin M` when \(M>0\). Reindexing by that equivalence preserves the sum. |
| `shiftAverage` | Reindexing the inner sum first and the outer sum second gives the complete rectangle exactly once. The two side lengths may differ. |
| `minimum_le_cost` | The range of the cost map is finite and bounded below. A given matching supplies its cost as a member, so the infimum lies below that cost. |
| `minimum_le_forcedZero` | The two embedded templates are valid for \(2\le k\le n\le m\). Their finite sums have the coefficients independently checked below. The assumption \(w_{00}=0\) removes the distinguished entry from the total. |
| `minimum_eq_registeredCost` | Pairing two embeddings and reversing the equality witness gives each inclusion between the two cost sets. No nonemptiness or sign hypothesis is needed for equality of their infima. |
| `registeredCost_le_forcedZero` | The bridge rewrites the literal registered infimum to the helper minimum. The coefficient, quantifiers, zero location and summed array agree with the bound. |
| `extremalBoard_cost_lower` | Injectivity allows at most one slot with column zero. If such a slot exists, the cost is \(k-1\). If it does not, the cost is \(k\). |
| `extremalBoard_sum` | For each row, separating column zero leaves \(n-1\) ones for \(n>0\). Summing over all rows gives \(m(n-1)\). |
| `minimum_extremalBoard` | The general upper estimate gives \(k-1\) on this board. The pointwise lower estimate passes to the infimum since the first \(k\) rows and columns furnish a matching. Positivity of \(m(n-1)\) justifies cancellation. |

## Counts and boundary cases

Set \(L=k-1,\ M=m-1,\ N=n-1\). Count all \(MN\) shifts of family A with integer weight \(m-L\) and all \(MN\) shifts of family B with weight \(L\). The total family weight is \(mMN\). For any fixed edge, the counts below include multiplicity.

| Location of edge | Weighted occurrences |
| --- | ---: |
| Distinguished zero | \((m-L)MN\) |
| Row zero, positive column | \(LM\) |
| Positive row, column zero | \(LN\) |
| Positive row, positive column | \((m-L)L+L(L-1)=LM\) |

The zero contributes no cost. Every other edge has multiplicity at most \(LM\), since \(N\le M\). This yields the ratio \(L/(mN)\) by division by the total weight. I independently enumerated all 455 triples \(2\le k\le n\le m\le14\) in exact integer arithmetic, checking row and column injectivity, all edge counts, and total weight times matching size. The finite argument above covers arbitrary sizes. In particular, the second template retains two valid edges at \(k=2\), saturation at \(k=n\) preserves the column bijection, and the column-zero comparison is equality at \(m=n\).

## Last correction and statement identity

The second check reported one remaining goal in the proof of injectivity for `axis`. In the branch identifying the zero slot with a successor, projecting to natural values gives `bad : 0 = (a + includeIndex h v).val + 1`. The revised line reads `exact (Nat.succ_ne_zero _ bad.symm).elim`. The reversed equality asserts that a natural successor is zero, so elimination of that contradiction proves the branch. The correction changes the proof of injectivity and preserves the embedding, matching families, bounds and public signatures. [Second run diagnostics](https://github.com/tharunekam/math-work/actions/runs/47250611387)

I checked both occurrences of the literal `sInf` expression in the bridge against `OMA.S_arxiv_2602_07563.minCost` after normalizing whitespace. The verified 1,063-byte reference copy has canonical Git blob `6979e5347712064105573b3ba33bb22e64e97e77` and SHA-256 `57d864ceb55054f81c846e7d957925b4c8e19219d004b0e13e995eeef2cb9c63`. The four reviewed modules contain no proof placeholders or newly declared axioms. The transitive axiom output for their nine public theorems is recorded above. [Registered W08 statement](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/statement.lean)
