# Continuing the integer interval beginning at 10²⁴

The preceding W13 computation excludes the half-open interval from 10²⁴ through 1000000000392979441335480, with the right endpoint excluded. See [the W13 corollary](https://github.com/tharunekam/math-work/blob/79f24703d16d88d8705b0a641f11df443dce4941/research/math-fleet/workers/w13/runs/20261204T0600Z/analysis/search/CONTINUOUS_INTERVAL_COROLLARY.md).

This continuation begins at the preceding right endpoint and covers the 1,073,741,824 wheel multiples 360360·t for 2775002776093294043 ≤ t ≤ 2775002777167035866. Twenty endpoints survive the thirteen-shift sieve using primes up to 25,000. Factoring consecutive predecessors excludes all twenty; the first failing shifts have counts 11, 7, 1, 1 at k=1,2,3,4, respectively. The certificate contains the complete factorizations and 239 recursive primality certificates. The independent verifier recomputes every sieve survivor from the original interval and checks every reported divisor count.

For endpoints above 97,368 the upstream necessary-wheel theorem forces 360360 to divide any endpoint satisfying the exact Erdős 647 inequality. Combining this theorem with the finite computation excludes every integer in

    [1000000000392979441335480, 1000000000779913045032120).

The 386,933,603,696,640 consecutive integers here abut W13's 392,979,441,335,480 integers, giving a combined span of 779,913,045,032,120 from 10²⁴. This calculation does not exclude all integers between 24 and the start of the span, or classify any endpoint beyond its right edge. The large-interval enumeration is checked by ordinary arithmetic code; its Lean kernel certificate has not been built. The separate 424-block Lean experiment concerns (10¹³,2·10¹³].

From this directory reproduce the original scan, or unpack the stored original search result and run the independent verifier.

```sh
python3 ../search/search.py search.json --lower 1000000000392979441335480 --count 1073741824 --chunk 4194304 --multiplier 360360
python3 ../search/verify.py search.json > receipt.json
```

The raw certificate is stored as search.json.gz. The source check includes equality at W13's excluded right endpoint. [Upstream wheel proof](https://github.com/lefttosolve2/open-math-agents/blob/953e2cd5d504d25f7cd57167baf6064f859530b9/reductions/Erdos647.erdos_647.R3.lean)
