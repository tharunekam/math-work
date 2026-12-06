# Mark reversal in the five remaining registered distance proofs

An earlier row can replace a later row whenever there is an injective edge-preserving map from the earlier graph into the later graph that interchanges vertices zero and one. Both marked vertices have the same degree hypotheses. Exchanging them preserves graph distance, ordinary vertex degree, and the condition on their neighbors.

| Distance | Original branching rows | Original extensions | Retained branching rows | Reversal witnesses | Retained extensions |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2 | 3218 | 49607 | 2463 | 59 | 37844 |
| 3 | 3203 | 49993 | 2528 | 44 | 39312 |
| 4 | 3267 | 52094 | 2209 | 58 | 35034 |
| 5 | 2609 | 41856 | 1628 | 33 | 26022 |
| 6 | 1049 | 16960 | 674 | 6 | 10851 |

The four files under `checker/near-reversals/` record every chosen injection and every maximal interval of reachable row indices. The distance-six plan remains at `checker/distance-six-reversed-copies.json`. Counts refer to the physical one-edge extensions in the original baselines. No wall-time improvement is assumed.

The replay reads the original packed fields from each registered candidate, including its declared bit widths. For the automatic distance-four encoding, an existing simple path of seven or fifteen edges closes the new edge into an eight- or sixteen-cycle. Those two alternatives consume no residual payload. The direct traversal requires every decoded residual word to be fully consumed and every referenced child to have a smaller index.

Run from the worker directory with `python3 search/marked_flip_quotient.py . checker/near-reversals/distance-*.json checker/distance-six-reversed-copies.json`. The independent Lean schema check keeps the two numerical page proofs as explicit premises and checks three concrete rows. The separate public checker runs the complete distance-six proof without those premises.
