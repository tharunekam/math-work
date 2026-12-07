# The 40-point extremizers on 90 labelled sites

There are exactly **3,453** four-term-progression-free 40-subsets of the interval from 1 to 90. Reflection gives 1,727 orbits. Exactly one board is fixed by reflection, with zero-based binary mask `1144912180865504706700821303`.

| Points in the first 45 sites | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Labelled boards | 17 | 247 | 890 | 1,145 | 890 | 247 | 17 |

| Interval width | New shapes with both endpoints present | Labelled 40-sets in that interval |
|---|---:|---:|
| 87 | 2 | 2 |
| 88 | 10 | 14 |
| 89 | 230 | 256 |
| 90 | 2,955 | 3,453 |

Every mask is listed in `catalogue40.json`. Each exact-span shape contributes one board for every feasible translation. The two known 87-site extremizers, 129748919153371776719903287 and 142869426419483925776917867, agree with the previous complete catalogue at c3204a204d5960d83a1c55975f3466da73441c71.

## Exhaustion

The separate earlier full 90-site upper bound establishes maximality. Its native priority predates this classification. The existing 21+19, 22+18, 23+17 and 24+16 portions give the 2,308 unequal labelled cases. Their exact provenance and the balanced proof are recorded in `BalancedSearch.md`. For the new 20+20 case, the shorter parity list for each population was explicitly partitioned into 785 disjoint intervals. The full replay examined 113,308,089 left words, 420,234,097 near nodes, 256,081 residual states, and 24,247 literal physical board candidates after deletion-tree pruning. Exactly 573 representatives passed the final symmetry convention. Mirroring adds 572 boards. A separately folded search gave the same unique fixed board.

The catalogue verifier recalculates the shorter parity-list lengths, the exact endpoints of every disjoint piece, and the parity counts. It checks cardinality and every literal physical four-term progression for each representative; it constructs every reflection, proves uniqueness, and verifies every translation of every anchored shape is present. The exact exchange-closed 383-board balanced subset is contained in the result.

## Endpoint extensions

There are exactly **14 labelled 41-sets on 91 sites**. All of them contain site 91 because the 90-site cap is 40. Each therefore comes from adjoining site 91 to one of these 3,453 boards. The verifier rejects any extension creating a progression ending at that site, and then tests every physical progression again in each survivor. The resulting 14 masks include the earlier first 41-point witness `2029079511990021470404095213` from immutable commit 5443b454. None of the 14 admits site 92, giving an independent short derivation of the earlier 92-site upper bound. The numerical values 40 on 90, 41 on 91, and 41 on 92 retain their existing priority.

For 93 sites, adjoining two boundary sites to a 40-point first or last 90-window gives exactly 14 distinct 42-sets. Any further 42-set must include all of the six boundary coordinates 0, 1, 2, 90, 91, 92 in zero-based indexing. The separate six-site calculation has no bearing on the complete 90- and 91-site results.

## Verification and formal interface

Run `node balanced.cjs --check balanced-progress.json` to repeat the exhaustive balanced search. Run `node verify-catalogue40.cjs` for the physical catalogue and endpoint checks. The JSON row count is 785; all piece intervals are half-open. The four earlier unequal sections and their separate checkers remain available at 7370aa4bbfe32b69aadd553fb1eb1d2dd792d672 and 093569f6911952f00fdd91bbb60fb77c47f0e490.

`IntervalCaps.lean` joins the population implications to the full Boolean 90-site cap and proves the older 40-point witness. `EndpointLift.lean` proves the general successor catalogue theorem and the six-site alternative. `CatalogueConsequences.lean` records all fourteen 91-site witnesses, their distinctness, and the absence of an extension to 92 for each listed word. Its 92-site upper bound explicitly assumes the 91-site coverage and bound. `StockBridge.lean` binds the Boolean model to the actual one-based Finset proposition using the registered R2.H3.R1 physical adapter, including its attribution of the forward progression lemma to mucoucah. Finite catalogue coverage is established by the exhaustive native program. Compiler jobs and original stock verdicts are separate records.
