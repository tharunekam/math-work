# Exact bounded witness search near 10²⁴

## Result and scope

The recorded run rejected every one of **16,777,216 specified multiples of
360360**. This is a computational result supported by reproducible integer
certificates. It is not a Lean proof, a contiguous exclusion interval, or a
solution of Erdős 647.

The sample is exactly

\[
n=360360t,\qquad
2775002775002775003\le t\le2775002775019552218.
\]

Its endpoint values are

\[
1000000000000000000081080\le n
\le1000000000006045837278480.
\]

For every sampled endpoint, the certificate identifies some
\(k\in\{1,2,3,4,6,8,12,24\}\) for which
\(\tau(n-k)>k+2\). All these shifts satisfy \(0<k<n\).
There are no unresolved candidates in this sample.

The run took 2.609484970998892 seconds. The first two fixed congruence rules
rejected 6,291,456 multipliers. The complete congruence sieve rejected
16,777,069. Each of its 147 survivors was rejected by a separately recorded
list of distinct positive divisors of one predecessor.

## Reproducibility and files

The executed source is [run_search.py](run_search.py), SHA256
`8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0`.
Run it with Python, NumPy, SymPy, and GNU `factor` installed:

```sh
python -u run_search.py --output-dir fresh_output_directory
```

The recorded output is in [run_10e24_2p24](run_10e24_2p24/):

- [request.json](run_10e24_2p24/request.json) fixes the exact interval,
  residue formulas, bounds, and divisor-count margins.
- [fixed_rules.json](run_10e24_2p24/fixed_rules.json) records the two
  elementary residue rules and their divisor seeds.
- [sieve_rules.jsonl.gz](run_10e24_2p24/sieve_rules.jsonl.gz) contains all
  52,288 ordered rules as `[modulus, shift, residue, new_rejections]`.
- [stages.json](run_10e24_2p24/stages.json) records cumulative coverage.
- [sieve_survivors.json](run_10e24_2p24/sieve_survivors.json) lists all 147
  surviving multipliers in increasing order.
- [candidate_records.jsonl](run_10e24_2p24/candidate_records.jsonl) gives
  each survivor's exact divisor certificate, factor-tool transcript, and
  separately labeled exploratory cofactor tests.
- [remaining_candidates.json](run_10e24_2p24/remaining_candidates.json) is
  the empty list.
- [summary.json](run_10e24_2p24/summary.json),
  [receipt.json](run_10e24_2p24/receipt.json), and
  [SHA256SUMS](run_10e24_2p24/SHA256SUMS) bind the result and versions to the
  unchanged source and recorded artifacts.
- [run_10e24_2p24.stdout.log](run_10e24_2p24.stdout.log) is the outer
  harness's verbatim stdout capture. It is outside the output manifest,
  since the final progress line was printed after that manifest was made.

Receipt SHA256:
`8f80b10212f8aac33a63b1bb69938513ae0165b44c414b72407534ab2e2b58e9`.
Summary SHA256:
`f0a0a7dca1342ab0681b80e48d8e76170777c362ee4f02e3057bec2d86896fe9`.
Manifest SHA256:
`92f62962c13394458ec903bd136035ea4008255c90bf9fc9ecd155dcae0f7ce5`.

The receipt's `argv` records the semantic replay command; the execution
harness additionally supplied Python's `-u` stdout-buffering option.
Replay of the integer certificates does not require SymPy or factorization.
The raw summary records `independently_replayed: false` because it was
written by the original run. A later independent review is recorded
separately without changing these frozen artifacts.

## Why every sieve rejection is valid

Write \(W=360360\). A fixed rule first removes
\(t\equiv1\pmod4\), because \(32\mid Wt-8\). The six divisors of 32 and
their complementary divisors in \(Wt-8\) are twelve distinct divisors:
the global endpoint bound ensures \(32^2<Wt-8\). Twelve exceeds the
shift-eight budget of ten.

The other fixed rule removes \(t\equiv7\pmod8\), because
\(192\mid Wt-24\). The fourteen divisors of 192 and their complements
give at least 28 divisors, exceeding the shift-24 budget of 26. Again
\(192^2<Wt-24\) holds throughout the sample. These rules leave only
even multipliers and multipliers congruent to three modulo eight.

For each of the eight shifts \(k\), the remaining sieve uses every prime
\(p\le65536\) coprime to \(W\), with largest modulus 65521. It removes

\[
t\equiv kW^{-1}\pmod p.
\]

Here \(k\mid W\), so both \(k\) and \(p\) divide \(n-k\), and
\(\gcd(k,p)=1\). Consequently the seed set

\[
S_{k,p}=\{d:d\mid k\}\cup\{pd:d\mid k\}
\]

has exactly \(2\tau(k)\) distinct elements, all dividing \(n-k\) and
bounded by \(kp\). The run verifies

\[
(24\cdot65521)^2<n_{\min}-24.
\]

Thus every seed is strictly below its complement in \(n-k\); the seed
set and its complement set give \(4\tau(k)\) distinct divisors. For all
eight shifts this exceeds \(k+2\):

| Shift k | τ(k) | Certified lower bound 4τ(k) | Budget k+2 |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 4 | 3 |
| 2 | 2 | 8 | 4 |
| 3 | 2 | 8 | 5 |
| 4 | 3 | 12 | 6 |
| 6 | 4 | 16 | 8 |
| 8 | 4 | 16 | 10 |
| 12 | 6 | 24 | 14 |
| 24 | 8 | 32 | 26 |

Primality of the modulus is stronger than this argument needs:
\(p>1\), the inverse identity, and \(\gcd(p,W)=1\) suffice. The
implementation nevertheless generates the moduli using an exact
Eratosthenes sieve. Rejection counts count only indices still alive, so
overlapping congruence classes never inflate coverage.

## Exact certificates after the sieve

For each surviving multiplier, the program writes a predecessor as
\(n-k=cu\). The bases are \(c=k\) for all eight forms when \(t\) is even.
For \(t\equiv3\pmod8\), the bases at shifts eight and 24 are respectively
16 and 96; the other six bases remain \(k\). Each decomposition is
checked with Python's arbitrary-precision integers.

A proper divisor \(1<d<u\) with \(d\mid u\) yields actual divisors

\[
E=\{ah:a\mid c,\ h\in\{1,d,u/d,u\}\}.
\]

The program deduplicates this set, checks that every element is positive
and divides \(n-k\), and rejects only when its cardinality exceeds
\(k+2\). This verification is valid even if \(d=u/d\), if the returned
factor is composite, or if a large factor makes the small-seed square
bound unavailable. No factor's primality is trusted.

The 147 explicit rejections occurred at shifts 24 (86), 12 (34), eight
(15), six (six), four (five), and one (one). For example,

\[
n=1000000000001980299722400
\]

fails at shift one because

\[
n-1=20230643287\cdot49429965513977,
\]

and its four distinct divisors
\(1,20230643287,49429965513977,n-1\) exceed the budget of three.

All SymPy probable-prime labels concern integers above \(2^{64}\) and
are explicitly uncertified. A negative label only suggests a cofactor
to factor; it never supplies a rejection certificate. A positive label
never proves a prime or a valid endpoint. All final conclusions above
depend only on congruence coverage and explicit integer divisibility.

## Coverage by stage

| Applied rule | Newly rejected | Remaining |
| --- | ---: | ---: |
| t ≡ 1 mod 4 | 4,194,304 | 12,582,912 |
| t ≡ 7 mod 8 | 2,097,152 | 10,485,760 |
| Small moduli, shift 1 | 7,719,137 | 2,766,623 |
| Small moduli, shift 2 | 2,049,995 | 716,628 |
| Small moduli, shift 3 | 534,297 | 182,331 |
| Small moduli, shift 4 | 137,083 | 45,248 |
| Small moduli, shift 6 | 34,201 | 11,047 |
| Small moduli, shift 12 | 8,404 | 2,643 |
| Small moduli, shift 8 | 2,037 | 606 |
| Small moduli, shift 24 | 459 | 147 |
| Explicit divisor lists | 147 | 0 |

This finite result offers no uniform bound on the sieve or on the length
of a search needed to find an endpoint. In particular, it neither proves
the nonexistence of a larger solution nor closes the growing-prefix to
whole-window gap discussed in
[PRIME_COFACTOR_ROUTE.md](../PRIME_COFACTOR_ROUTE.md).
