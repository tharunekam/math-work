# Independent review of the thirteen-shift continuation

**PASS: exact source/configuration review and complete independent replay
of all 53 archives, all ordered congruence counts, and all four explicit
divisor certificates.**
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
semantics. Original v2 remains stopped on its archived candidate, whose
independent subsequent resolution is recorded separately.

## Independent execution result

The stand-alone review process returned exit 0 in 208.827848713001 seconds.
It reused the frozen independent standard-library archive checker, bound
to the v3 source/configuration hashes, absolute index origin, and 13
shifts. It never imported the search program, consulted an exploratory
cofactor Boolean to justify rejection, or called a factorizer. Trial
division separately reconstructed the 6,536 small test moduli. The raw
search summary retains its original `independently_replayed=false`; this
separate receipt records the later replay.

| Check | Result |
| --- | ---: |
| Checked adjacent archives, indices 011–063 | 53 |
| Multipliers covered | 889,192,448 |
| Individually replayed modular rules and first counts | 4,503,304 |
| Congruence rejections including the fixed rules | 889,192,444 |
| Sieve survivors | 4 |
| Explicit divisor rejections | 4 |
| Individual positive divisors checked | 116 |
| Unresolved endpoints | 0 |

The four survivors occurred in chunks 012, 024, 055, and 063, with
respectively 32, 32, 20, and 32 distinct positive divisors in their
rejection certificates. The repeated checking covered all 53 archive
hashes and all internal member manifests, exact residue progressions and
first-rejection counts, survivor lists, arbitrary-precision endpoint and
factor identities, all explicit divisor counts/remainders, stop status,
final source binding, and the top-level output manifest. The 25,905,923
total output bytes fit within the 32 MiB cap.

| Artifact | SHA-256 |
| --- | --- |
| Frozen run manifest | `ed2c9ab32e3e1ba27a4808b2d55e0d7667116eedf5a3fdc6ba407539b2ebc898` |
| Frozen run summary | `5f0f7d6da20a272c3ddab59880ad7daf52476f717697ff49108e7061a04c0231` |
| Frozen run receipt | `7edded135e4b1d4facbcec9259d215f17f086cbc469f239b772a8cb9474e41c0` |
| Independent v3 driver | `e428c5cb09e0bec91fa5e8d0b36c65dea5bdb5638b93a977fcdd893dbfee4db4` |
| Independent v3 full receipt | `a7d0f8df428dd393f610cce4c409e0f9ebe4784eb019df76a77560a7896beebc` |

The detailed per-chunk records are in `WITNESS_CONTINUATION_V3_REVIEW.json`.
Together, v1, the completed v2 prefix plus its separate follow-up, and v3
cover exactly 1,090,519,040 consecutive multipliers with no unresolved
endpoint. `NECESSARY_WHEEL_BRIDGE_REVIEW.md` gives the separate inference
to all integers in the bounded window using the prior upstream necessary
wheel theorem. The interval-wide result is an external arithmetic replay;
only the separately identified concrete candidate rejection has a new
Lean proof. The global Erdős 647 existence question remains open here.
