# A resolution proof for every placement of four empty reflection pairs on [1,90]

A progression-free subset of [1,90] must miss both members of at least five pairs {i,91−i}. This packet gives an independently replayable resolution proof of that unrestricted statement. Stronger bounds from a separate direct search appear in SkewThirtyNine.md.

The certificate lists 463 sets of pair labels. If all the pairs in any one listed set met a progression-free selection, choose one occupied member of every pair in that set. A Boolean variable records each orientation. Every physical four-term progression supported on the pairs forbids the orientation that selects its four members. For all 463 listed sets, the resulting clauses imply the empty clause. The verifier starts each clause from a physical progression and checks every subsequent resolution step, with no assumed clauses.

| Quantity | Verified total |
|---|---:|
| Distinct four-pair omission patterns | 148,995 |
| Obstructions | 463 |
| Smallest and largest obstruction | 15 and 37 pairs |
| Physical progression clauses across all certificates | 103,787 |
| Binary resolutions across all certificates | 1,052,597 |

Every possible four-pair omission pattern is disjoint from at least one obstruction. The checker enumerates every increasing four-tuple directly. If a selection had at most four empty pairs, extend those labels arbitrarily to four and choose the certified obstruction disjoint from them. Every pair of that obstruction would then meet the selection. The resulting progression gives a contradiction.

Run `node verify-463-reflection-obstructions.mjs` with Node 20 or later. An optional directory as the first argument writes one JSON proof per obstruction. Each proof contains the original progression starts and differences and two earlier clause indices for every derived row. The independent resolution verifier recomputes the physical clauses from these starts and differences and checks for the empty final clause. The exact per-obstruction counts are in reflection-certificate-counts. The ordinary Lean pilot for the 15-pair obstruction is run 47668801973. The complete 463-obstruction certificate has been verified by the included programs.
