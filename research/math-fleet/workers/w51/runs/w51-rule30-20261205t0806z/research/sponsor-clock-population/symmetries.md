# Translations of the period-five and period-seven western lock profiles

Index positive western depths by $k+1$, where $k=0$ is the neighbor of the alternating center. Write $v_t(k)$ for its color at time $t$. The following periods and translations describe the reconstructed rows.

| Right prefix | Initial bits fixed | Spatial period $w$ | Depth translation $D$ per two ticks | Black sites per period on even ticks | Black sites per period on odd ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| 28998 | 49 | 155 | 31 | 88 | 68 |
| 1891 | 57 | 728 | 312 | 389 | 342 |
| 3793493 | 74 | 728 | 312 | 389 | 342 |

Every row agrees with its parity representative read $D\lfloor t/2\rfloor$ cells deeper. Two times $i,j$ and a displacement $d$ satisfy $v_i(k+d)=v_j(k)$ at every depth exactly when $i$ and $j$ have the same parity and
$$d + D\lfloor i/2\rfloor \equiv D\lfloor j/2\rfloor \pmod w.$$
The two parity representatives have different weights. A prefix of ten cells distinguishes every incorrect translate of either representative in the 155-cell orbit. Eleven cells suffice in the 728-cell orbit.

## Earlier results and phase convention

The pinned sponsor source is `86e18fa1a764f0b208cb6de174422dfcc345dfdd`. In `Rule30SidewaysLocks.lean`, the three driven eastern examples enter their locks at physical ticks 15, 27 and 29. `Rule30PeriodTwoQuintupleExclusions.lean` gives the period-155 sideways mass law for the white-start wall vanishing at 0 modulo 10, with 68 black cells. `Rule30PeriodTwoPreperiodicWalls.lean` gives the period-728 law for `gate25Trace`, which vanishes at 0 and 4 modulo 14, with 342 black cells. The black-start lock rows above are in these same two space-time orbits. Our boundary words are the sponsor words shifted by 5 and 7 physical ticks, respectively. Reconstruction uses only the later entries of the boundary clock, so it commutes with these temporal shifts. Thus the earlier spatial lengths and the white-phase weights are already present in the sponsor work.

The candidate statements associate these phases to the three prefix families at time zero, describe their black-start rows, and identify the full set of space-time translations. Running `node symmetries.mjs` recomputes all rows using the sideways recurrence, checks the ring and physical time samples, then tests all 300,876 combinations of displacement and time phases across the three examples. The two period-seven prefixes give the same western array. These records are independent finite computations. Formal verification of the corresponding worker candidates is recorded separately.

Sponsor sources are [the lock families](https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa1a764f0b208cb6de174422dfcc345dfdd/lean/Ruliology/CellularAutomata/Rule30SidewaysLocks.lean), [the pure gap-five law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa1a764f0b208cb6de174422dfcc345dfdd/lean/Ruliology/CellularAutomata/Rule30PeriodTwoQuintupleExclusions.lean), and [the alternating gap-two/five law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa1a764f0b208cb6de174422dfcc345dfdd/lean/Ruliology/CellularAutomata/Rule30PeriodTwoPreperiodicWalls.lean).
