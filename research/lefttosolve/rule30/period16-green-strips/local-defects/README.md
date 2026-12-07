# Local defects between two exact Rule 30 Green sums

Consider the orbit from one black cell at the origin. At age `t`, moving offset `j` denotes physical site `j − t` on the left. Once `t ≥ 71609`, the two cells at offsets 53508 and 53509 are simultaneously black exactly when `t % 16 = 8`. Their joint temporal frequency is 1/16. The stationary center-column frequency remains open.

The left sum through 53,452 adjacent pairs has phase word `0xd2d2`. The left sum through 53,541 pairs and the right sum through four pairs both have word `0xeeee`. Consequently, the interval of 89 left pairs at offsets 53,452 through 53,540 has XOR word `0x3c3c`. Among these 89 individual Green responses, precisely 39, 47, 35 and 49 change on a four-phase shift when the initial phase is congruent to 0, 1, 2 and 3 modulo 4, respectively. The three responses at offsets 53,481, 53,508 and 53,523 change at every phase. These are response counts; the two-cell statement above refers directly to the actual black cells.

`NextBoundary.lean` and `MatchedBoundary.lean` establish the two cut values. `PhaseObstruction.lean` gives an interval bound for an arbitrary interior sequence glued between the two boundary terms. If the interval has length `n`, the response has `b` positive phases and its interior changes at lag four in `d` positions, then `|2b − n| ≤ d + 4`. `AnnulusPulse.lean` checks the three individual witnesses and binds the 1/16 pulse to physical cells. `AnnulusCensus.lean` checks every constituent pair, its Green response and the exact phase counts. The 71,609-step reachability proof, the finite return and the unbounded singleton binding come from [the earlier trajectory certificate](../singleton/README.md).

Use the pinned Lean 4.33.1 release and run the existing replay from the repository root.

```sh
python3 research/lefttosolve/rule30/period16-green-strips/singleton/replay.py --local-defects --output /tmp/rule30-local-defects
```

This compiles all 92 prerequisites and five conclusion modules in dependency order, rejects compiler warnings and verifies every named axiom audit. The reference file records the original commands, source hashes, object hashes, stdout and exit statuses for the five conclusion modules. [Native receipt](receipt.json)
