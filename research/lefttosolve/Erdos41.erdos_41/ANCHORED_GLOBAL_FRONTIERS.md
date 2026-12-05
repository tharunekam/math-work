# Preloading the equality coordinate in the global rank 9–11 searches

Suppose the global minimax for strictly increasing nonnegative B₃ rows of length `n` is `p/q`. Every minimizing row starts at zero by `FrontierExtremizer.first_eq_zero`. It attains the bound at some rank `i`, where `q` divides `p*i^3`. At each of these three particular ratios exactly one such rank lies in the interval from 1 through `n`. The mathematical forcing lemma is `FrontierExtremizer.forced_coordinate` in 64c771dcbd347374f2a0303e6dd17322441914b0. Thus a search for minimizers can preload that entry before earlier positions are chosen.

| n | Ratio | Forced rank | Forced value | All normalized inclusive states | Inclusive states with preloaded entry |
|---:|---:|---:|---:|---:|---:|
| 9 | 278/729 | 9 | 278 | 7,152 | 5,236 |
| 10 | 215/512 | 8 | 215 | 44,943 | 10,944 |
| 11 | 119/256 | 8 | 238 | 392,692 | 47,440 |

Earlier insertions can fall below an old entry. In addition to checking `x+a+b=c+d+e` and `2*x+a=c+d+e`, the search checks `3*x=c+d+e` against the full old set. When the forced coordinate is reached it is simply emitted. Every coordinate before the anchor is smaller and later coordinates are larger. The full outputs contain exactly one leaf per case.

`anchored_global_frontier.mjs` SHA-256 `c736f087693c6ac9b41a0b0081f21cad0d99275d230096423350799ebbfeac07`. The original execution ran the same program body in V8 with cross-check mode enabled. In that mode the program independently builds every old triple sum in an ordinary set and checks each candidate collision against it. Every tested bit predicate agreed. Local reproduction is `node anchored_global_frontier.mjs --cross-check`.

```jsonl
{"rank":9,"numerator":278,"denominator":729,"anchorRank":9,"anchor":278,"levels":[1,3,17,134,889,3173,1017,1,1],"states":5236,"leaves":[[0,2,8,21,45,54,122,194,278]]}
{"rank":10,"numerator":215,"denominator":512,"anchorRank":8,"anchor":215,"levels":[1,3,20,188,1760,7550,697,697,27,1],"states":10944,"leaves":[[0,2,5,14,34,47,143,215,303,406]]}
{"rank":11,"numerator":119,"denominator":256,"anchorRank":8,"anchor":238,"levels":[1,3,23,270,3453,24682,8593,8593,1782,39,1],"states":47440,"leaves":[[0,1,7,29,38,55,144,238,311,451,607]]}
```

This is a native exhaustive check of uniqueness conditional on sharpness. The positive witnesses and the general equality-coordinate lemmas already have kernel receipts. The nine-term sharpness theorem has a full kernel receipt at 5d0e8941af25e6c82e14ba9d9be53e4d884c2cc0. Kernel verification of the remaining global lower bounds is tracked separately.
