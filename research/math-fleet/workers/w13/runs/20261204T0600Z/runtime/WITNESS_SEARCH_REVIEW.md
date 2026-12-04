# Independent review of the bounded witness search

**PASS: source review, exact rule coverage replay, and all explicit divisor
certificates.** Reviewer: `/root/local_toolchain`.

This review concerns exactly `2^24` multipliers of 360360 near `10^24`.
It does not assert a global exclusion or a completed Lean proof of the
finite search. All 16,777,216 specified endpoints are rejected by checked
arithmetic certificates. The full Erdős 647 theorem remains unproved.

## Frozen artifacts and independent replay

| Artifact | SHA-256 |
| --- | --- |
| `analysis/search/run_search.py` | `8b1a9db412a519fe28b948391443e56b2f8a7c88125ae7a07c16c112279243c0` |
| Search `receipt.json` | `8f80b10212f8aac33a63b1bb69938513ae0165b44c414b72407534ab2e2b58e9` |
| Search `summary.json` | `f0a0a7dca1342ab0681b80e48d8e76170777c362ee4f02e3057bec2d86896fe9` |
| Search `SHA256SUMS` | `92f62962c13394458ec903bd136035ea4008255c90bf9fc9ecd155dcae0f7ce5` |
| Independent `review_witness_search.py` | `17777caf18d99b7864c9d9bc4b4f95eb334ebbd534d0db4e963eab3e8dd57077` |
| Independent `WITNESS_SEARCH_REVIEW.json` | `7b1ad676f6dc5d1d2df0feb23d8919810b66cf09b94324afce24cfb680fff5b9` |

All nine search-manifest entries were recomputed and matched. The independent
checker uses only Python's standard library, a `bytearray` coverage mask,
and integer arithmetic. It does not import the search source, NumPy, or
SymPy. It does not call a factorizer or primality test on any cofactor.
Trial division independently confirms the small modulus list; primality of
those moduli is not needed for the rejection proof.

Observed command from the math-work repository root:

```text
python research/math-fleet/workers/w13/runs/20261204T0600Z/runtime/review_witness_search.py
```

The process exited 0. Its internal elapsed time was 4.7069130429954384
seconds; the structured review receipt preserves all output hashes and
every reconstructed stage count. The author's search receipt separately
records exit 0 and 2.609484970998892 seconds for the frozen search source.

The independent replay checked all 52,288 ordered rules, each rule's
first-rejection count, the full exact survivor list, all 147 post-sieve
rejection certificates, and all 4,212 listed positive divisors individually.

| Coverage component | Multipliers |
| --- | ---: |
| Fixed odd-residue certificates | 6,291,456 |
| Subsequent congruence rules | 10,485,613 |
| Explicit divisor certificates after the sieve | 147 |
| Unresolved | 0 |
| Total | 16,777,216 |

Among the 147 sieve survivors, 122 belong to the even branch and 25 to the
odd branch `t=3 mod 8`. The explicit rejection shifts are: k=1 for one
endpoint, k=4 for five, k=6 for six, k=8 for fifteen, k=12 for thirty-four,
and k=24 for eighty-six. These records are a partition of the exact sieve
survivors, with no missing or duplicate endpoint.

## Exact interval

Let W=360360 and N=16,777,216. Independent integer arithmetic gives

| Quantity | Exact value |
| --- | ---: |
| `ceil(10^24/W)` | 2775002775002775003 |
| Last multiplier, inclusive | 2775002775019552218 |
| First endpoint, inclusive | 1000000000000000000081080 |
| Last endpoint, inclusive | 1000000000006045837278480 |

The interval is `t_start ≤ t < t_start+N`. Its first multiplier is 3 modulo
8 and its last is 2 modulo 8. It has 8,388,608 even multipliers and
2,097,152 in each odd residue class modulo 8.

## Fixed odd-residue certificates

For t=1 or 5 modulo 8, Wt−8 is divisible by 32. The six divisors of 32,
paired with their complements in Wt−8, give at least 12 divisors, exceeding
the shift-8 budget 10. This uses `32²<Wt−8`, which holds throughout the
declared interval. These two classes contain 4,194,304 multipliers.

For t=7 modulo 8, Wt−24 is divisible by 192. The fourteen divisors of 192,
paired with their complements, give at least 28 divisors, exceeding the
shift-24 budget 26. The strict bound `192²<Wt−24` also holds throughout.
This class contains 2,097,152 multipliers.

Thus the fixed stage leaves 8,388,608 even multipliers and 2,097,152 odd
multipliers congruent to 3 modulo 8. These arithmetic branch counts and
the implementation's output counters agree in the independent replay.

## Even branch

For even t, set `q=n/24−1`. Then `n=24(q+1)`. The eight candidate prime
forms and their exact factorization bases are:

| Shift k | Form f(q) | Base c in `n−k=c*f(q)` |
| ---: | --- | ---: |
| 1 | 24q+23 | 1 |
| 2 | 12q+11 | 2 |
| 3 | 8q+7 | 3 |
| 4 | 6q+5 | 4 |
| 6 | 4q+3 | 6 |
| 8 | 3q+2 | 8 |
| 12 | 2q+1 | 12 |
| 24 | q | 24 |

Each cofactor is coprime to its displayed base. At shifts 1 and 24,
the bare divisor-count bound permits a prime square, but the corresponding
cofactor is 2 modulo 3 and cannot be square. The other displayed budgets
directly force a cofactor with at most two divisors. All cofactors exceed
one in the declared interval. Therefore all eight forms would have to be
prime for a genuinely good endpoint.

## Surviving odd branch

For t=3 modulo 8, set `q=(n−24)/96`. This is an integer and
`n=96q+24`; q is odd and 2 modulo 3.

| Shift k | Form f(q) | Base c in `n−k=c*f(q)` |
| ---: | --- | ---: |
| 1 | 96q+23 | 1 |
| 2 | 48q+11 | 2 |
| 3 | 32q+7 | 3 |
| 4 | 24q+5 | 4 |
| 6 | 16q+3 | 6 |
| 8 | 6q+1 | 16 |
| 12 | 8q+1 | 12 |
| 24 | q | 96 |

Again the bases are coprime to their cofactors. In particular, the oddness
of the shift-8 and shift-24 cofactors is needed for bases 16 and 96; the
given residue class ensures it. The shift-8 cofactor can be square, but
any composite cofactor already gives at least `5*3=15` divisors, exceeding
its budget 10. The shift-24 factor gives `12*tau(q)≤26`, hence q must be
prime. The shift-1 prime-square alternative is excluded modulo 3.

## Uniform certificate for the modular sieve

The large congruence sieve does not need these branch-dependent bases. For
any k in `{1,2,3,4,6,8,12,24}`, k divides W. If an integer p>1 is coprime
to W and p divides Wt−k, then kp divides Wt−k. The seed set

`divisors(k) ∪ {p*d : d∈divisors(k)}`

has exactly twice `tau(k)` distinct elements, all dividing Wt−k and all at
most kp. If `(kp)^2<Wt−k`, complementary pairing therefore gives at least
`4*tau(k)` distinct actual divisors. The required margins are:

| k | `4*tau(k)` | Budget `k+2` |
| ---: | ---: | ---: |
| 1 | 4 | 3 |
| 2 | 8 | 4 |
| 3 | 8 | 5 |
| 4 | 12 | 6 |
| 6 | 16 | 8 |
| 8 | 16 | 10 |
| 12 | 24 | 14 |
| 24 | 32 | 26 |

One global check, `(24*p_max)^2<n_min−24`, implies every needed strict
square bound. The forbidden multiplier residue is
`t ≡ k*W^(-1) mod p`. The modular inverse can be checked exactly by
`W*inverse % p == 1`. These rejection certificates do not require assuming
that p is prime: positivity, coprimality, divisibility, and the strict bound
are sufficient.

## Implementation and receipt findings

The search keeps large endpoints and divisor arithmetic in Python integers.
NumPy contains only the Boolean coverage mask and bounded indices; every
index is converted to a Python integer before constructing t or n. Stored
t, n, cofactors, and divisors are decimal strings, avoiding JSON consumer
rounding above 2^53. Interval endpoints, residue offsets, duplicate-rule
handling, ordered first-rejection counts, and coverage totals all match the
independent implementation.

The direct certificate generator forms a set before counting. This handles
the odd shift-8 case where the cofactor may be a square: equal complementary
factors are counted once. Each accepted record explicitly supplies more
than k+2 distinct positive divisors of n−k. The independent checker verifies
these facts directly, without trusting the factorizer's assertions about
whether its output factors are prime.

Any probable-prime test after the sieve is exploratory. A positive result
does not prove primality or a root witness. A Boolean negative result will
not be treated as a verified endpoint rejection without the recorded
arithmetic certificate required by the search. The independent checker
deliberately does not inspect the probable-prime Boolean at all: the result
rests on congruence/divisor certificates alone. The frozen author summary
retains `independently_replayed=false`; this separate review records the
subsequent independent replay without modifying the archived source or
execution artifacts.

No correctness defect was found. This establishes the stated bounded
arithmetic exclusion for multiples of 360360 only. It supplies neither a
global exclusion, a good endpoint, nor a Lean proof of the full problem.
