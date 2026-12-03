# Wolfram Rule 30 Prize 1 — literature and proof gaps

**Decision, 3 December 2026.** This is a US$10,000 prize for the first complete, correct solution accepted by Wolfram. Even exclusion of an eventual period of two for the single black seed remains open. The most specific lead below uses a December 2 identity to investigate period three. It has a cheap falsification test and no established path to the full prize. This is research planning. No proof, computation of new cases, or target claim was made. [Prize and terms][rules] · [Kit status by period][status]

## The exact target

Write $x(t,j)$ for the bit at time $t\in\mathbb N$, site $j\in\mathbb Z$. Initially $x(0,j)=[j=0]$. The next bit is the XOR of its left neighbor with the OR of itself and its right neighbor. Put $c(t)=x(t,0)$. The target is

$$\forall P\ge1\;\forall T\ge0\;\exists t\ge T,\qquad c(t+P)\ne c(t).$$

The OMA declaration is `Rule30.centerColumn_not_eventually_periodic`. In the sponsor kit the proposition is `Ruliology.CellularAutomata.Rule30Prize.Problem1`. The kit's `TransformsSeeds.problem1_iff_fc` matches the upstream definitions by proving an identity with its local copy of `centerColumn`. An independent OMA proof must still elaborate in OMA’s own project. [Upstream declaration][upstream] · [Sponsor bridge][bridge] · [OMA desk][desk]

## Proved equivalences ready to reuse

| Equivalent criterion for the single seed | Existing Lean theorem | What remains to establish |
|---|---|---|
| Every shift $(k+1)!$ fails at arbitrarily late times | `TransformsSeeds.problem1_iff_factorial_periods` | A mismatch for every $k$ after every onset. A fixed factorial covers only its divisors. |
| For every length $n$, at least $n+1$ distinct contiguous words occur in the center | `ShiftOrbit.problem1_iff_ncard_factors` | A lower bound at unbounded lengths. |
| The series $\sum c(t)X^t$ is irrational over $\mathbb F_2(X)$ | `PowerSeriesF2.problem1_iff_series_not_rational` | A Rule-30-specific obstruction to all rational descriptions. |
| The leading square Hankel matrices $(c(i+j))_{i,j<n}$ have unbounded rank over a chosen field | `LinearRelations.problem1_iff_hankel_rank_unbounded` | A family with a proved, unbounded rank lower bound. |
| Every nonempty finite word fails as an eventual repeating block | `Rule30StripCertificates.problem1_iff_no_word` | Coverage of all lengths and arrangements. |

The catalog records proofs of the equivalences. In each row the rightmost assertion still carries the open single-seed dynamics. [Catalog and theorem files][catalog]

## Where the established arguments stop

- **Reading a second column.** Jen's theorem says at most one spatial column can be eventually periodic. Recovering the western neighbor uses $x(t+1,j)\mathbin{\mathrm{XOR}}(x(t,j)\mathbin{\mathrm{OR}}x(t,j+1))$. On a white center tick the eastern bit matters. If the center had period $P$, the masked-Jen theorem would force eastern mismatches at white center ticks arbitrarily late. That is consistent with a periodic center. For an arbitrary fixed right half, every requested center sequence has a unique completing left half. Proving that completion incompatible with the single seed is the missing constraint. Rules 90, 150 and 210 even share the pair-periodicity obstruction with an eventually constant center. [Jen proof][jen] · [Masked theorem][masked] · [Realization and comparison rules][real]
- **Reading a moving diagonal.** Rowland proves periodic right diagonals at fixed depth. In the integer-row representation, $c(t)$ reads bit **$t$** of row $t$. A period for each fixed bit index supplies no common control when the index moves with time. The December 3 cyclic-strip theorem excludes doubly periodic histories that match a wide, specified part of a sufficiently old single-seed left-edge row. A hypothetical periodic center would supply only a one-site time trace. The construction of such a matching history is missing. [Rowland, §§2 and 5][rowland] · [Integer-row identity][integer] · [Cyclic-strip theorem][cyclic]
- **Finite computations.** The base kit proves $T+P\ge16{,}359$ under eventual periodicity. Dyer and collaborators’ Human Verified submission improves this to **$T+P\ge131{,}055$** using a certified $2^{17}$-bit prefix. A separate submission proves $T+d\ge65{,}537$ for any monic eventual $\mathbb F_2$ recurrence of order $d$. Both bounds allow arbitrarily late onset. The 2022 paper claiming a solution also needs an implication from a positive frequency of nonlinear operations across a spacetime cone to nonperiodicity of one column. Its simulations and correlations do not supply that implication. [Period certificate][bound] · [Recurrence certificate][rec] · [Earlier claim, §5][claim]
- **Specific words and unrestricted onset.** The kit rules out constant tails in every column. To exclude period two, `Rule30PeriodTwo.not_eventually_period_two_of_Q01` reduces the task to a sufficient condition on the zero-driven left half. `Q01` asks whether every finitely supported starting half-row gives a white bit at depth one at some even time. Width at most 52 guarantees such a tick by time 96. Additional special families are known. The alternative `Rule30PeriodTwoSideways.CQ01_iff_Psi` asks whether the uniquely forced left half has infinite support for **every** finite right half. For least period three the finite words reduce up to phase to `001` and `011`. For `001`, it would suffice to show that no finite zero-driven left half can keep column $-1$ eventually in the three-phase pattern `(0, *, 1)`. The `011` word has a separate open condition `C3w w011`. `Rule30EtherThreeNotAbsorption.not_absorptionT_t001` refutes one proposed uniform absorption condition. Dyer and collaborators also exclude all words $1^b0^q$ but 81 possible pairs in their theorem, valid at any onset. The realizability of the listed exceptions requires separate analysis. [Period-two bridge][cq] · [Width-52 theorem][q52] · [Period-three reductions][p3] · [Refuted absorption condition][abs] · [Two-run exclusions][runs]

## First questions for a future owner

**One fixed lag, two offsets.** Take $H=2^k>4$ and compare $c(H+1)$ with $c(H+4)$. An eventual period of three forces their equality for every sufficiently large $k$. Molina and collaborators’ existing `Rule30SameAgeLucasCarry.center_same_age` writes $c(H+r)$ as the XOR of $x(H,-r)$ and a correction indexed by the nonzero binary submasks of $r$. At both proposed offsets there is only one such submask. Their `band_step` propagates these coefficients between diagonal indices **at fixed $k$**. It gives no scale-to-scale recurrence. [Same-age identity, `band_step` and `center_same_age`][same]

1. **Finite falsification question.** Let $A_k$ be the XOR of the two western bits at sites $-1,-4$ in row $H$, and $B_k$ the XOR of the two correction bits in the cited identity. Does the existing $2^{17}$-bit computation already give two indices $3\le k,\ell\le15$ with the same pair $(A,B)$ and different next-scale mismatch bits $c(2H+1)\mathbin{\mathrm{XOR}}c(2H+4)$ at their respective scales? A witness rules out the specific proposal that these two bits determine the next mismatch. A sample without such a witness leaves the proposal unproved. The published staged row calculation and `Rule30Window.row` with `row_testBit` can supply the western samples. No new prefix record is needed. [Certified prefix and source][bound] · [Existing row computation][window]
2. **Single-seed proof question.** Is $A_k\ne B_k$ forced for arbitrarily large $k$? A positive theorem would eliminate eventual period three, including both words and every onset. A negative answer would only rule out this particular dyadic comparison. A finite-state argument here would need to prove its transition law for the actual seed across $k\mapsto k+1$ and control which states recur. Re-expanding the two coefficients or recording finitely many positive mismatches would leave that gap open. The separate `Rule30DyadicDefectParity` identity could cross-check proposed relations through parity of horizontal `11` occurrences. Its published constraints under assumed periodicity prove no mismatch. [Same-age identity][same] · [Dyadic defect theorem][defect]

The reviewed ledger abstracts and headline names, current kit sources, and titles of the 25 open kit PRs did not identify work on this exact two-offset scale test. Nearby work includes PR #23 on age $2H-1$ and unbounded deeper run-boundary sources, and PR #460 on six eastern readouts under a `001` tail. The OMA desk's two existing reductions concern long intervals with restricted temporal runs and escape under a prescribed periodic driver. These are distinct from the proposed test. Public metadata cannot resolve unpublished or unlisted overlap. [Published entries][ledger] · [PR #23][pr23] · [PR #460][pr460] · [OMA reductions][desk]

## Versions and ownership

`Rule30Jen` and `Rule30Prize` define the objects. `Rule30RightPeriods` and `Rule30Prize` are the direct prerequisites of `Rule30SameAgeLucasCarry`. The two December 2 identity modules are on kit main at `a3cb8cac34ceb391a6a1e7fa99f845898c2913b3`. The sponsor ledger at 12:37:26 UTC on December 3 advertised Lean 4.35.0, Mathlib `56a005855e` and verifier kit **`5fb591588cfa869bfdc47946799b5ddd70a903d1`**. Its import list omitted those two modules. Their accepted essays provide the source, and any later sponsor-facing work must check the then-current imports. This review used the published sources and verifier statuses. It did not rerun Lean. [Kit main snapshot][kit] · [Sponsor verifier and module list][ledger]

The same ledger had 426 Problem 1 entries, all partial, including 424 labeled Lean Verified. It showed zero Prize Claimed tags across the three problems. At fleet-control revision 1189 (12:39:17 UTC), Rule 30 occurred in no assignment or target, and w09’s lease still named `mo-121687`. The OMA root API returned zero live agents, no solution, and four open children in two reductions. External researchers have plainly been active on the prize. These are point-in-time checks of public records. [Wolfram status definitions][review] · [Canonical fleet control][control] · [Exact OMA root][desk]

[rules]: https://www.rule30prize.org/
[kit]: https://github.com/WolframInstitute/Rule30PrizeKit/tree/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3
[status]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/README.md#status-by-period
[upstream]: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Other/Rule30.lean#L81
[bridge]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/equivalents/Rule30Equivalents/TransformsSeeds.lean#L704
[desk]: https://lefttosolve.com/api/problems/Rule30.centerColumn_not_eventually_periodic
[catalog]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/equivalents/CATALOG.md#2-status-of-the-equivalent-forms
[jen]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30Jen.lean#L248
[masked]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean#L68
[real]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L187
[rowland]: https://wpmedia.wolfram.com/uploads/sites/13/2018/02/16-3-4.pdf
[integer]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/equivalents/Rule30Equivalents/IntegerRows.lean#L100
[cyclic]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30EffectiveCyclicStrips.lean#L239
[bound]: https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-8d0638
[rec]: https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-3041db
[claim]: https://arxiv.org/pdf/2207.13237#page=3
[cq]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L306
[q52]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryWidth52.lean#L39
[p3]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean#L134
[abs]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30EtherThreeNotAbsorption.lean#L110
[runs]: https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-cacfbd
[same]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean#L288
[window]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30Window.lean
[defect]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30DyadicDefectParity.lean
[ledger]: https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions.json
[pr23]: https://github.com/WolframInstitute/Rule30PrizeKit/pull/23
[pr460]: https://github.com/WolframInstitute/Rule30PrizeKit/pull/460
[review]: https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions
[control]: https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json
