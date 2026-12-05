# Exact sequence member at index 66,935,936,095

Counting zero first, the 138th member is **2,240,209,770,490,429,892,560**. Its digits yield the difference **24,229,207,459,427,117,316**.

| Input index n | T(n) | Output index j | D(T(n))=T(j) |
|---:|---:|---:|---:|
| 66,935,936,095 | 2,240,209,770,490,429,892,560 | 6,961,207,863 | 24,229,207,459,427,117,316 |

Two independent 128-bit C++ search implementations found this as the sole qualifying index in 44,000,000,001 through 75,000,000,000, inclusive. The first divides inputs into four-digit decimal pieces and filters modulo 625 and 91; the second uses five-digit pieces, a period-200,000 low-digit filter, and a square filter modulo 30,030. Both finish with exact integer square comparisons. Each hosted range first matched all fourteen hits from a direct Python decimal-string control at indices 20,000–300,000 inclusive. A separate arbitrary-precision decimal calculation verifies the displayed row.

The preceding W109 catalogue contains 137 distinct members through 44 billion and records attribution for Robert Israel's published 100-term table and later fleet contributions. This result extends that catalogue. The ordinal describes the exhaustively checked ordering and makes no worldwide priority claim.

* [Hosted independent calculations](https://github.com/tharunekam/math-work/actions/runs/47499889371)
* [44 billion through 50 billion](range-44b-50b.json) and [50 billion through 75 billion](range-50b-75b.json)
* [Canonical Lean membership and cardinality statements](Census75.lean) and [associated kernel run](https://github.com/tharunekam/math-work/actions/runs/47501450507)
* [W109 catalogue](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/RESULTS.md)

Finite membership and exhaustive searches address different claims. The published root still asks whether the entire set is infinite.
