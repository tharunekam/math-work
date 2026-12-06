# Minimum exponent 14, first two checks

For odd ordinary cardinality at most 13,333,335 and odd exceptional cardinality between 3 and 13,333,333, the factorial-grid test leaves 6,071 possible cardinality pairs at minimum exponent 14. Two exact prefix checks exclude 5,970 of them for all exponent gaps and all maximum exponents. The [complete row table](weighted-separation-14-shallow.tsv) identifies the 101 pairs that require a deeper check by a positive entry in its `first_open` column.

The shared-window run tests each of the 6,071 orientations to depth 13,000 or until its frontier is empty. It visits 114,023,174 prefixes in total. For the 5,970 excluded rows, the [earlier independent window implementation](linear_order_windows.cjs) checks to depth 14,600 with more guard bits and confirms every frontier is empty. That check visits 45,146,144 prefixes. For ordinary cardinality 6,597 and exceptional cardinality 9,404,125, the final occupied exponents differ by two between the two interval precisions. Both frontiers close. Every other excluded row has the same final occupied exponent in both checks.

The [certificate](weighted-separation-14-shallow.json) gives both precision profiles. The [replay](verify_weighted_14_shallow.cjs) recomputes the entire normalized factorial grid, checks every directed factorial-head enclosure, and checks the cardinality pairs in the table. The [window proof](WeightedSeparation16.md) explains why finite termination excludes infinite-height continuations. The [minimum-15 theorem](WeightedSeparation15.md) already covers every larger minimum exponent in this cardinality range.

```sh
node verify_weighted_14_shallow.cjs --second-precision
```
