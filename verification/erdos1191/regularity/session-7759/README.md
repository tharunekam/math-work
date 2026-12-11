# Finite endpoint and dyadic regularity proofs

Session `sess-20261211-2243-7759` formalizes finite steps of the W96/6b31
regularity argument using the unchanged endpoint predicates of session 3727.
It preserves the preceding work and attribution of e7c4, polarized-9c42,
c022, and cca8. These are research-support results for Erdős 1191(i).
The registered H2 and the critical-profile/isolation contradiction remain open.

## Proved sources and interfaces

| Source under `lemmas/` | New named public theorems | Main result |
| --- | ---: | --- |
| `DecreasingPairWeight7759.lean` | 14 | Exact pair-sum identity and decreasing-weight bound, specialized to actual natural square-root weights. |
| `DyadicShellIdentity7759.lean` | 23 | Explicit inclusive finite sums, cumulative and shell recurrences, and `2*shell=cumulative+F` under finite monotonicity. |
| `FiniteSquareTelescoping7759.lean` | 10 | Exact cumulative-square increment and finite interval product bounds. |
| `EndpointWeightCore7759.lean` | 10 | Exact positive label/mark enumeration, ordering, uniqueness and nonnegative weighted subset summation. |
| `EndpointMassLower7759.lean` | 12 | Gap injection derived from original consistency and the actual lower endpoint-mass bound. |
| `EndpointMassUpper7759.lean` | 2 | Actual upper endpoint-mass bound for every code and its original-consistency specialization. |
| `DyadicSquareBridge7759.lean` | 14 | Common-denominator dyadic prefix/product identities and finite terminal square bounds. |

The total is **85** named public support theorems. It is not a count of solved
problems, accepted registered targets, or leaderboard submissions. Private helper
declarations in the upper proof are checked as part of its complete module replay.

For a code `b`, let `F(N)` count positive original marks at most N,
`V(N)` sum `Nat.sqrt (N/a)` over those marks, and `S(N)` sum
`Nat.sqrt (N / b(d))` over the labels 1 through N. The proved finite sandwich is

```
(F(N)-1)*V(N) <= 2*S(N)
S(N) <= F(2*N)*V(N).
```

The lower inequality requires only the original `Consistent b`; the upper
inequality holds for every `b`. Natural subtraction and division retain their
ordinary total definitions. Thus zero code entries have zero weight and all
statements include N=0, empty mark lists, and singleton lists.

The dyadic bridge uses `a(j)=F(j)*2^(K-j)` for a fixed horizon K and proves
`prefixSum a (k+1)=2^(K-k)*cumulative F k` whenever k<=K. Its actual step product
is `(2^(K-j))^2*(F(j)*cumulative F j)`. Bounds L and U on those products over
start<=j<=K imply

```
L*(K+1-start) <= (cumulative F K)^2 - (before F K start)^2
             <= 2*U*(K+1-start).
```

`before ... 0=0`; every other before-prefix has its exact inclusive recurrence
interpretation. The proof does not assume monotonicity or a positive interval
length for this square bound. No rational or real cast is silently introduced.

## Verification and retained evidence

The compiler is the unmodified official Lean **4.33.1** release, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Every source compiled synchronously
with warnings treated as errors. Each new module passed a separate native
`leanchecker` replay over its genuine imported objects. The first finite-square
packet also records an entire fresh Std/import replay. Exact named axiom reports
use only `propext`, `Classical.choice`, `Quot.sound`, or no axioms.

The `pair/`, `dyadic/`, and `square/` directories retain the original foundation
receipts. `authenticate_all.py` checks their exact three source identities,
losslessly compressed proof objects, 47 named reports, and raw final command
streams without claiming a new native run. `authenticated-all.json` records
that independent offline check. The dyadic reproduction driver's runtime path
is portable through `DYADIC_LEAN_BIN`; its proof and native receipts are unchanged.

The three bridge packets are `bridges/lower/`, `bridges/upper/`, and
`bridges/dyadic-square/`. Their receipts bind every exact source, output object,
command, exit, and original raw stream. The two endpoint packets preserve the
unchanged 3727 dependency and the same Core SHA-256. Explanatory proof guides are
included in each packet. Any original diagnostic is distinguished from the
final passed receipt. The additional joint signatures under `bridges/integration/` passed strict compilation
and independent native target replay, checking nine exact contracts.

For the foundation objects, decompress each `*.olean.gz` beside its archive.
For a bridge, check its `objects.json` hash and extract `objects.zip` into that
packet's `build/` directory. The archives contain the actual checked objects;
they are not objects recompiled for archival purposes. Existing raw objects in
a working checkout may also be used after verifying their manifest hashes.
The individual `verify.py` drivers reproduce native checks with the pinned
runtime; their original receipts describe the exact observed invocations.

## Remaining mathematical scope

These statements close only their explicit finite integration obligations.
They do not identify the List enumerations with a separate Finset/rational
implementation unless that transport is separately proved. They do not prove
the analytic lower statistics, impossibility of a regular critical Sidon
profile, the isolation-scale obstruction, registered H2, or Erdős 1191(i).
Existing W9061606 and later branch results should be inspected before claiming
any further regularity lemma, to avoid duplicating an already proved interface.
No upstream PR or official stock-target acceptance is asserted here.
