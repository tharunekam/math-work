
CLAIMED(sess-20261209-0449-3727, 2026-12-09T05:18:00Z). For a finite set of remote labels, bound fixed pairs by two orientations per offset and middle mark. Prove a lower bound for the number of short-offset nonfixed pairs. Owned files `lemmas/EndpointGapPopulation3727.lean` and `lemmas/EndpointGapDenseBand3727.lean`. All eight finite theorems compiled with warnings as errors. The independent kernel replay is running. Specialize the population estimate to the original exponent band (p,q,t) = (2,2,3) at H = n^4 to force arbitrarily many nonfixed pairs with bounded offset. The full H2 remains open.
# Erdős 1191(i) shared ownership

The bounded Sidon profile problem is [Erdős 1191(i)](https://www.erdosproblems.com/1191). This branch continues the original w9061606 work at 2d699095beab6e3fbbc24651af80a246df980ac9. The full theorem is open.

| Exact target | State | Evidence and scope |
|---|---|---|
| `Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1` | MERGED | [Upstream #231094](https://github.com/lefttosolve2/open-math-agents/pull/231094) landed the exact prerequisite blob `29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f`. |
| Parent's H1 (endpoint transport) | SUBMITTED | The separate proof remains on [original #226118](https://github.com/lefttosolve2/open-math-agents/pull/226118). |
| Parent's H2.R1 (intrinsic exponent-band density reduction) | PUBLISHING(sess-20261209-0449-3727, 2026-12-09T04:58:25.153Z) | Restore the individual accepted verdict, replay the single reducer against a clean upstream base and submit it if the exact path is still available. Original source blob `a3c9d3e6b8bda0f07339b28d31de5ce654f27c91`. |
| H2.R1.H1 (positive density in every band) | CLAIMED(sess-20261209-0449-3727, 2026-12-09T04:58:25.153Z) | Reconcile the previous native pass and the stock parser errors in [run 48023502046](https://github.com/tharunekam/math-work/actions/runs/48023502046). Re-run the complete stock checker with the registered imports. |
| H2.R1.H2 (critical bounded-positive means) | OPEN | The genuinely open residual mathematical question remains. |

Owner of verification and filing for the two indicated rows: `sess-20261209-0449-3727`. All prior authorship and the earlier PR are preserved.

### A structural consequence of the open bounded-means case

PROVED(sess-20261209-0449-3727). Both orders of the lower marks give a fixed-offset involution. Fixed labels are determined by their orientation and middle mark, with a cross-orientation exclusion. [Lean source](lemmas/EndpointGapInvolution3727.lean), [independent kernel and all 13 named axiom audits](verification/erdos1191/endpoint-gap-involution/session-3727/involution-receipt.json). This sublemma is complete. The full bounded-means H2 remains OPEN.

The repaired 1,508-line registered H1 proof and its reduction passed a [focused compilation and independent kernel replay](verification/erdos1191/intrinsic-band/session-3727/focused/native-replay.json) of the complete proof bodies on Lean 4.33.1. The unchanged reducer has a fully accepted historical stock verdict and [byte-identical checker and registered import dependencies](verification/erdos1191/intrinsic-band/session-3727/reduction-input-comparison.json). The separate [clean full-import stock job 48232951301](https://github.com/tharunekam/math-work/actions/runs/48232951301) on the registered pair is queued.

DEAD_END(sess-20261209-0449-3727). Sidon uniqueness and recurrence along a subsequence at one bounded offset are compatible, even if both exchanged pairs stay in the same exponent band. The [explicit infinite Sidon set](verification/erdos1191/endpoint-gap-involution/session-3727/offset-countermodel.md) realizes at least H/2048 nonfixed starts for one h ≤ 64 along infinitely many H. Its endpoint means divided by H tend to zero along separate intermediate horizons. This is a mathematical construction, and the full all-horizon H2 remains open.

The [clean single-file stock attempt](verification/erdos1191/intrinsic-band/session-3727/stock-clean-attempt/reduction-receipt.json) reported an infrastructure fault while building the original FC1191 prerequisite within the stock 1,200-second limit. The [genuine setup](verification/erdos1191/intrinsic-band/session-3727/stock-clean-attempt/actual-fc1191-setup.json) resolved all 8,971 imports. The submission file was never evaluated in this attempt. The exact two-file hosted checker on pinned sources remains [run 48232951301](https://github.com/tharunekam/math-work/actions/runs/48232951301). Resume at the original FormalConjectures and registered parent build before running the unmodified checker again. The finite population module separately [passed strict compilation and all eight axiom queries](verification/erdos1191/endpoint-gap-involution/session-3727/population-initial-receipt.json). Its initial standalone kernel replay was killed by signal 9.
