# Actual low-annulus proxy mass for Erdős 1191

Session `sess-20261211-2239-0366`. This packet addresses the low weighted statistic left open in c022's local-horizon criterion. Preserve the original W96/W9061606, 3727, 6b31, polarized-9c42, cca8, c022 and 7759 attribution. Session l8f5 separately owns the remote-annular partition, window and second-moment estimates.

**Current status: complete source candidates and independent source/contract review; hosted strict compilation and kernel verification are pending.** No PROVED or registered-target acceptance is inferred from this source review.

## Exact objects and hypotheses

Use the original `Erdos1191.EndpointTriangle` endpoint code, marked finite sets and value function, `Erdos1191.EndpointScale.count`, and `AssignedProxyWeightCCA8.proxyWeight`. For natural indices `i <= j <= K`, define:

```text
P = (markPrefix b (4^j)).filter (fun a => 4^i < a)
D = 2^K
W = sum a in P, proxyWeight D a
A = sum t in Ico i j, 2^(K-(t+1)) * count b (t+1)
```

Thus P is the actual physical annulus `(4^i, 4^j]`. The count interval includes i and excludes j, and each summand uses the next scale `t+1`. The only mean premise for the mass estimates is the finite lower bound

```text
forall t, i <= t -> t < j -> 4^t <= m * value b (4^t).
```

There is no upper-mean premise, assumed density profile, desired weighted-mass bound, fixed-jump property, positivity of m, or nonempty-interval assumption. The code consistency premise is exactly the original one.

## Three owned obligations

| Obligation | Exact conclusion | Source |
| --- | --- | --- |
| Actual annulus comparison | `A <= 2*W + 2^(K-i)*count b i`; for a consistent code, `A <= 2*(W+D)` | `lemmas/LowAnnularWeightBridge0366.lean` |
| Lower mass with correction | `(j-i)^2 * 4^K <= 16672*m^2*j*(W+2^K)^2` | `lemmas/LowAnnularProxyMass0366.lean` |
| Absorb the correction | Assuming `66688*m^2*j <= (j-i)^2`, prove `(j-i)^2*4^K <= 66688*m^2*j*W^2` | Same mass module |

The bridge module exposes `annulus`, `prefixMass`, `proxyMass`, `annular_prefix_le_proxy`, and `annular_prefix_le_corrected_proxy`. The mass module exposes `low_annular_proxy_mass_with_correction` and `low_annular_proxy_mass`. The seven independent contracts in `ExpectedTypes.lean` expand the actual finite sets and counts; three definition anchors check that the new names mean precisely the intended original objects.

## Derivation and constants

Split each intermediate prefix at `4^i`. Its excluded initial prefix has `count b i` marks. Its remaining marks are exactly the appropriate filtered subset of P. Reflect the annular count sum into the original `DyadicMass.mass_bounds` sum by `t -> K-(t+1)`. The map is injective because `t+1 <= j <= K`; that genuine mass theorem bounds the annular part by `2W`.

The finite geometric identity retains its endpoint term:

```text
(sum t in Ico i j, 2^(K-(t+1))) + 2^(K-j) = 2^(K-i).
```

It bounds the excluded-prefix contribution without an early floor or dropped term. For a consistent code, original `EndpointTriangle.interval_capacity` implies `count b i <= 2*2^i`, so the correction is at most `2D`. This gives `A <= 2*(W+D)`.

For each t in the finite interval, reuse the original `CodeEnergy.count_lower`:

```text
4^t <= 1042*m^2*(t+1)*(count b (t+1))^2.
```

Rescaling to horizon K and using `t+1 <= j` gives

```text
4^K <= 4168*m^2*j*(2^(K-(t+1))*count b (t+1))^2.
```

On a nonempty finite interval, choose a summand of least size. Its lower square bound and the fact that every other summand is at least as large imply `(j-i)^2*4^K <= 4168*m^2*j*A^2`. The empty interval is handled first. Combining with the bridge squares its factor two, yielding `16672 = 4*4168`.

For absorption, put `n=j-i` and `Q=16672*m^2*j`. The corrected estimate is `n^2*D^2 <= Q*(W+D)^2`, and the width condition is `4Q <= n^2`. When n is positive, D is positive and the estimate forces Q to be positive. If W were smaller than D, then `(W+D)^2 < 4D^2`, contradicting these bounds. Therefore `D <= W`, and `(W+D)^2 <= 4W^2` gives the factor `66688 = 4*16672`. For n=0 the desired conclusion is immediate. No cancellation assumes positivity before deriving it.

## Original dependencies and verification

The dependency baseline is `bccc97daeb2c9bc529e2fe638d33ba4eb2d49959`. `dependency-provenance.json` records exact immutable paths, Git blobs, byte sizes and SHA256 hashes. Eight genuine dependency modules are retained. The original W96 extractor and its 49,777-byte input are also preserved: candidate blob `cdee8a947b5807285b0800bb85ff051c98c31737`, SHA256 `c19239dad954f005c0fcd7de814af62475f8909b0801e26a06ddc6978526e193`; extractor SHA256 `c307b4734bcf5ab741700f2d872483e82aeab9d9533d48f8b7222001e263aa89`. Running that unchanged extractor reproduces the 43,672-byte `W96WeightInput` source with SHA256 `09c45b123949af64bccfc762c69d0b3598a15ea455f779e13ea8b8003921c8c8`.

The planned gate uses the exact upstream Lean4.33.1/FC/Mathlib pins, genuine original imports, strict synchronous compilation with warnings as errors, all named public-declaration axiom audits, exact independently stated contracts, and separate target-module kernel replay. All source bytes, commands, stdout/stderr, resource reports and real objects must be preserved, including failed attempts. A target-module replay is not a fresh replay of every imported Mathlib object. The original rational packet is unchanged.

## Mathematical boundary

These finite bounds provide an actual low-annulus input, rather than assuming the desired proxy mass. They do not by themselves establish c022's strict numerical test or sufficient slack after the remaining losses. The remote statistics remain a separately owned argument, and the documented isolation exponent gap remains open. The earlier coarse-allowance obstruction and floor-too-early counterexample are unchanged. This packet does not claim registered H2, the root theorem, a stock-checker verdict, an upstream filing or leaderboard credit.

## First native attempt and precise repair

Run48905541287 at `f1d20918908eb83ed50c0adf34c2923c3546193d` authenticated the original extraction and passed all eight immutable dependency compiles, 92 generated axiom reports, fifteen original reports and eight independent kernel replays. The next strict compile failed only at bridge line139: `omega` did not retain the nonnegativity of a power while using the already proved geometric identity. The repair replaces that two-line tactic step by `exact Nat.le.intro (geometric_interval i j K hij hjK)`. No theorem statement, hypothesis or contract changed. Repaired source SHA256 `8a5b7a3cf387c606d8b50714e119f2af43cb16579a79af26448c11d26db71330`; a fresh full gate is pending.

The complete original failed artifact16585582596 is retained under `attempts/run-48905541287/artifact.zip`: 2,444,533 bytes, SHA256 `d7ae5ddb7183cfc763f7f775720b31e23617484af9797c7c97242583aaca1099`. Every one of its150 members was checked against the149-entry manifest plus the manifest itself. Raw metadata, exact failed diagnostics, command records, failure review and the independent source repair review accompany it. Its native main and contract stages were not run; no candidate acceptance is inferred from the successful dependency prefix.
