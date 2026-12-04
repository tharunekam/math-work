# Contiguous multiplier extension: frozen runs and follow-up

This extends the initial [2²⁴-multiplier sample](README.md) on the same
arithmetic progression, with no intervening multiplier skipped. These
computations concern only multiples of 360360. They do not exclude an
interval of consecutive integers or establish the full Erdős 647 result.

## Second runner: exact stop after eleven chunks

[run_chunks.py](run_chunks.py) parameterizes the sample and preserves
each completed chunk in one lossless tar-gzip archive. The archive
includes its request, fixed congruence rules, every ordered sieve rule
with its first-rejection count, all surviving indices, all direct divisor
certificates, any unresolved candidates, a summary, a timing receipt, and
an internal checksum manifest. The outer index binds each archive hash to
its multiplier endpoints and source/configuration hashes.

The [configuration](chunk_extension_config.json) requested 64 chunks of
2²⁴ multipliers, beginning immediately after the initial sample and
stopping on the first chunk with an unresolved candidate. Its frozen
[summary](run_10e24_extension_64/run_summary.json) records exactly that
stop, after 11 complete chunks numbered 000 through 010:

| Quantity | Value |
| --- | ---: |
| First multiplier | 2775002775019552219 |
| Last completed multiplier | 2775002775204101594 |
| Multipliers examined | 184,549,376 |
| Congruence rejections | 184,547,803 |
| Explicit divisor-list rejections | 1,572 |
| Unresolved in original run | 1 |
| Archive bytes | 3,937,117 |

The unresolved multiplier was \(t=2775002775190558722\), giving
\(n=1000000000067669741059920\). All eight exploratory cofactor tests
reported probable primes; none was used as certified primality.
The [separate arithmetic follow-up](candidate_followup_chunk010.json)
rejects this candidate **at shift five**. Its predecessor

\[
m=n-5=1000000000067669741059915
\]

is divisible by 155. The four seeds \(1,5,31,155\) and their four
complements in \(m\) are eight distinct positive divisors, since
\(155^2<m\). Eight exceeds the budget of seven. This computation does
not require the primality of 5 or 31: each positive divisor, its
distinctness, and its exact remainder have been checked directly.

Combining the immutable stopped run with this follow-up disqualifies
every one of its 184,549,376 sampled endpoints. The original archive
continues to report one unresolved candidate, faithfully reflecting the
state when that runner stopped.

- Frozen runner SHA256: `87e22c2f936971213ad30ae70f4e8c073ae2786a3f9b9ce4b73dc358e196d8af`.
- Configuration SHA256: `3ab61591eec78d47e7d4248b0d9f7e3f21a81cffa858edff7e777dcc00e56fc4`.
- [Run receipt](run_10e24_extension_64/run_receipt.json) SHA256: `dcb71c1b9c6f432004e3bf4423071009e016dcfd7067cac0fd3c682e91c358fe`.
- [Run summary](run_10e24_extension_64/run_summary.json) SHA256: `9947958bb2e2f8e68d903d20f8cd42d04d5f5257c838b562ee88cc626885dd22`.
- [Outer manifest](run_10e24_extension_64/SHA256SUMS) SHA256: `a5fd24ec1d7df738e47ffdc4a1d52ec86a19d876f27d0af5a9b937a291b8eb3b`.
- Follow-up certificate SHA256: `643ec65368cb097118898cd31e89a78aebfc5948904741c14c2a380347cafe04`.

## Third runner: five additional exact filters

The [third runner](run_chunks_v3.py), separately frozen from the stopped
run, resumes at multiplier 2775002775204101595. Its
[configuration](chunk_continuation_v3_config.json) requests the remaining
53 chunks, numbered 011 to 063, through multiplier 2775002776093294042.
It retains the original eight exploratory cofactor tests and exact
divisor-certificate requirement. Only the congruence sieve is extended.

Each added shift \(k\) divides the wheel. If a tested modulus \(p\)
coprime to the wheel divides \(n-k\), then the \(2\tau(k)\) seeds
\(d,pd\) with \(d\mid k\) and their complements give
\(4\tau(k)\) distinct positive divisors. Each listed shift has a strict
margin, with the same square cutoff as the original run:

| Added shift | 4τ(k) | Budget k+2 |
| ---: | ---: | ---: |
| 5 | 8 | 7 |
| 9 | 12 | 11 |
| 10 | 16 | 12 |
| 18 | 24 | 20 |
| 20 | 24 | 22 |

The runner explicitly checks shift positivity, divisibility into the
wheel, all margins, the maximum shift in the square cutoff, contiguity
with the stopped run, and the exact final boundary. The configuration
also binds the preceding run summary and separate follow-up certificate.
No large-integer probable-prime label is used as a rejection certificate.

- Third runner SHA256: `3b868f5172b59ee2c16df050d11159cbfb515c9439723129d75173837751b8c6`.
- Third configuration SHA256: `66f4134833fd7a81c76186e7874d2a65fb0c10d6a5c094368c62c8b334c0e71f`.
- Shared frozen arithmetic helper SHA256: `8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0`.

The [completed v3 run](run_10e24_continuation_v3/run_summary.json)
processed all 53 requested chunks in 205.33081690999825 seconds. Its
congruence rules rejected 889,192,444 multipliers and explicit divisors
rejected all four survivors. It left zero unresolved multipliers. Its
53 lossless archives occupy 25,826,745 bytes.

- [V3 summary](run_10e24_continuation_v3/run_summary.json) SHA256: `5f0f7d6da20a272c3ddab59880ad7daf52476f717697ff49108e7061a04c0231`.
- [V3 receipt](run_10e24_continuation_v3/run_receipt.json) SHA256: `7edded135e4b1d4facbcec9259d215f17f086cbc469f239b772a8cb9474e41c0`.
- [V3 manifest](run_10e24_continuation_v3/SHA256SUMS) SHA256: `ed2c9ab32e3e1ba27a4808b2d55e0d7667116eedf5a3fdc6ba407539b2ebc898`.

Combined, the initial run and the two extension runs cover 65 adjacent
chunks of 2²⁴ multipliers: **1,090,519,040 wheel multiples**. The single
follow-up at shift five is essential to that total. The original run
receipts retain their literal progression-only scope. A separate
consecutive-integer inference uses the existing upstream wheel theorem;
see [CONTINUOUS_INTERVAL_COROLLARY.md](CONTINUOUS_INTERVAL_COROLLARY.md).
