# A future rank capacity bound for scattered anchors

Let R be any finite list of prescribed values in a B₃ set, and let U be a further interval/domain predicate on the as-yet unspecified values. For an upper deadline H, test every x≤H outside R that satisfies U. Keep x exactly when the three necessary insertion masks at x, 2x and 3x are all zero. Denote this list by Q(H). These tests allow anchors on either side of x.

Suppose a prospective increasing distinct row must have its first j entries at most H, and only s additional non-anchor positions remain. Every one of these j entries lies among the old anchors at most H or the individually available new values. Thus

    j ≤ |{r∈R : r≤H}| + min(s, |Q(H)|).

For the first bound, map each of the j entries into the concatenation of the low old anchors and Q(H). For the second, map them into the concatenation of low old anchors and the remaining s slots. A nodup list cannot exceed the length of a list containing it, even when that latter list has repetitions. Taking the minimum gives the displayed inequality. The rule can be tested at every future deadline. Its failure at one rank refutes the anchored extension.

`FrontierFutureCapacity.lean` supplies source for choice_mem, capacity and rank_capacity in list-form B₃, against the kernel-verified one/two/three-copy exclusions. That new module is queued for pinned kernel replay. Both the candidate pool predicate and the rank deadline are explicit arguments.

## Native exchange benchmark

There are exactly 936 ranked 20-term extensions of the three seeds of `rank12-low-price-spectrum.json` at cap (11/10)i³: 357 from the first seed, 480 from the second, 99 from the third. For each such completed row, remove up to four values and allow arbitrary positions for their replacements, subject to the strict ordering and unit cubic deadlines. This test requires none of the original twelve seed entries to survive.

No exchange within distance four produced a unit-cubic 20-term row. The q=7 witness in `SingerCubicTwenty.md` lies elsewhere. Exact candidate intersections were computed with ordinary sums and the three insertion masks. The masked pool also enforces ascending enumeration of newly inserted values. Identical anchor sets can share an exhaustive check, since the only excluded candidates are the anchors and the new values already passed in ascending order; an originally removed value may return. Roots keeping a value above 8000 are immediately impossible. No search budget triggered.

| Number removed | Anchor roots actually evaluated | Search nodes |
|---:|---:|---:|
| 1 | 1358 | 1358 |
| 2 | 21428 | 21428 |
| 3 | 179705 | 190732 |
| 4 | 987241 | 9264359 |

For radius four the 936 rows were split into twelve slices of 78. Repeated anchors are shared inside each slice, so across-slice repetitions contribute to the displayed count. Run `node verify_frontier_exchange_radius_four.mjs` to repeat the full exact enumeration. The numerical search is external to Lean.
