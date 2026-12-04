# Independent review of the thirteen-shift continuation

**Source and configuration review: PASS. Exact archive-replay results will
be recorded after the independent checker completes.**
Reviewer: `/root/local_toolchain`.

| Artifact | SHA-256 |
| --- | --- |
| `analysis/search/run_chunks_v3.py` | `3b868f5172b59ee2c16df050d11159cbfb515c9439723129d75173837751b8c6` |
| `analysis/search/chunk_continuation_v3_config.json` | `66f4134833fd7a81c76186e7874d2a65fb0c10d6a5c094368c62c8b334c0e71f` |
| Frozen arithmetic helper `run_search.py` | `8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0` |
| Previous stopped run summary | `9947958bb2e2f8e68d903d20f8cd42d04d5f5257c838b562ee88cc626885dd22` |
| Separate resolution of its unique unresolved candidate | `643ec65368cb097118898cd31e89a78aebfc5948904741c14c2a380347cafe04` |

I compared the complete source diff against the reviewed v2 runner and
recomputed all five listed digests. The source now accepts a nonempty,
duplicate-free configured list of positive integer sieve shifts. It checks
that every k divides 360360 and `4*tau(k)>k+2`. The original eight
exploratory cofactor shifts must be included. The uniform square cutoff
uses the largest actual shift; that maximum remains 24. No acceptance
predicate, factorization arithmetic, archive layout, or exploratory
primality semantics changed.

The five additional shifts are sufficient for congruence certificates:

| k | tau(k) | Paired lower bound 4 tau(k) | Budget k+2 |
| ---: | ---: | ---: | ---: |
| 5 | 2 | 8 | 7 |
| 9 | 3 | 12 | 11 |
| 10 | 4 | 16 | 12 |
| 18 | 6 | 24 | 20 |
| 20 | 6 | 24 | 22 |

Each k divides 360360. For an allowed p dividing `360360t−k`, the two
disjoint seed families `d | k` and `p*d` each have tau(k) members, and
their complements double the count under the strict square bound. Thus
no additional prime-cofactor theorem or primality test is needed at the
five added shifts. They are rejection filters only. The original eight
exploratory prime labels still cannot establish that an endpoint is good.

The requested continuation starts at multiplier `2775002775204101595`,
exactly one more than the last stored v2 multiplier. Its absolute indices
are 011–063; its endpoint arithmetic uses the local zero-based offset,
so the absolute index is not accidentally applied twice. The source
checks the initial adjacency and configured final multiplier and endpoint.
If all 53 chunks complete, they cover 889,192,448 multiples of 360360,
ending at `t=2775002776093294042`, `n=1000000000392979440975120`.
The first n is `1000000000072550050774200`.

The 32 MiB output cap and stop-on-unresolved behavior retain the v2
semantics. This source review by itself does not establish any v3 endpoint
coverage. Original v2 remains stopped on its archived candidate, whose
independent subsequent resolution is recorded separately.
