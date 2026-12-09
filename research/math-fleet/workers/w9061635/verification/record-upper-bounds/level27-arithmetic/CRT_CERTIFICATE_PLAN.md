# Exact CRT certificates for the next Wilson levels

The original registered definitions are `OMA.S_oeis_a059958.a` and `OMA.S_oeis_a059958.base`. The fixed native compiler is Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The mathematical library commit is 0df444a360eaa60ab8c11dca51a86af692955474.

## Completed arithmetic coverage

The final exact predicate removes all powers of each trial prime and excludes a residual requiring k further distinct prime factors whenever it falls below p^k. It covers every modular representative in each interval.

| Record index | First-prime cutoff | Feasible prefix classes | Representatives | Maximum trial prime |
| --- | --- | --- | --- | --- |
| 24 | 23 | 6674 | 166977 | 163 |
| 24 | 24 | 11373 | 36452 | 163 |
| 24 | 25 | 19976 | 10344 | 163 |
| 25 | 22 | 788 | 13505 | 137 |
| 25 | 23 | 1254 | 1921 | 137 |
| 25 | 24 | 2052 | 409 | 137 |
| 25 | 26 | 5961 | 32 | 137 |
| 26 | 26 | 52603 | 1113957 | 173 |

Every entry has zero potential and zero unresolved cases. These are exact ordinary-arithmetic results. Actual native Lean verdicts are tracked separately in the run receipts.

## Mathematical interfaces

`PrimePrefixCompletion.prime_intersection_completion` proves the minimum product forced by the exact intersection with the first t primes. `PrunedPrefixLists.smallSubsets_complete` proves coverage of the pruned increasing-subset enumeration. `PrefixClassCoverage.no_count_of_prefix_classes` connects the finite prefix classes to the full original prime-count bound.

`PronicSubsetSum.pronic_root_subset_sum` represents every pronic root as a negative-idempotent subset sum. `PronicHalfSums.pronic_root_half_pair` splits that subset into two half-lists. `PronicRangeTree` and `PronicBalancedCheck` prove the interval-tree pruning and its modular wraparound.

`PrefixPilotCore` supplies the exact executable predicate. `TrialCountSound.rejectRemaining_sound` proves its prime-count soundness. `ExecutableClassSound.reject_class` connects that precise executable implementation to every original pronic root in the given interval.

Every source is complete Lean text with zero placeholders. Compilation and axiom audits remain necessary for each new source.

## Certificate representation

Represent a prime class by its selected-prime list, explicit negative idempotent coefficients, and the integer lower endpoint. Check the prime list, distinctness, diagonal residues, off-diagonal residues, the modulus exceeding the witness, and the lower endpoint against the minimum completion product. Then apply the existing pure `check` function to the two coefficient half-lists.

The selected-prime projection of the entire row list must equal the exact `smallSubsets` output grouped by cardinality. This equality supplies a linear-time kernel completeness check. A proof for each bounded group of rows supplies the corresponding `List.all` result. The final assembly joins these groups and invokes the original prime-count implication.

The index-25 cutoff of 22 primes gives 788 classes and 1131520 half-list entries. The cutoff of 23 primes gives 1254 classes and 2346496 half-list entries, while reducing the actual representatives to 1921. The index-24 cutoff of 23 primes uses 9027840 half-list entries. Native timing chooses between these measured alternatives.

## Native feasibility

The four-class pure pilot runs at https://github.com/tharunekam/math-work/actions/runs/48243765779. It includes zero, 107, 478 and 35979 candidate roots. Its largest case is conditional on actual preceding native throughput. Full reflective certificate generation and scheduling should use those observed native timings.

The already checked direct index-25 input consists of two native proof archives from run 48213849308, totaling 7574153 candidates. They provide an independent kernel comparison for the new reflective certificate. The original index-24 direct job remains recorded at run 48233682168.

The H3 registered filing remains subject to live signed-queue and pending-path deconfliction. The upstream H2 solution was authored and filed by @ddanila in PR 230749. The original independent fleet verification and the new arithmetic reflection sources retain their separate provenance.
