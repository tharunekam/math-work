# Actual low-annulus proxy mass for Erdős 1191

Session `sess-20261211-2239-0366`. This packet addresses the low weighted statistic left open in c022's local-horizon criterion. Preserve the original W96/W9061606, 3727, 6b31, polarized-9c42, cca8, c022 and 7759 attribution. Session l8f5 separately owns the remote-annular partition, window and second-moment estimates.

**Current status: all three owned finite low-annular obligations are PROVED and RELEASED.** The successful hosted run and complete artifact passed independent authentication and the root rerun. This is finite research support; the registered H2 and root remain open.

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

The completed gate uses the exact upstream Lean4.33.1/FC/Mathlib pins, genuine original imports, strict synchronous compilation with warnings as errors, all named public-declaration axiom audits, exact independently stated contracts, and separate target-module kernel replay. All source bytes, commands, stdout/stderr, resource reports and real objects must be preserved, including failed attempts. A target-module replay is not a fresh replay of every imported Mathlib object. The original rational packet is unchanged.

## Mathematical boundary

These finite bounds provide an actual low-annulus input, rather than assuming the desired proxy mass. They do not by themselves establish c022's strict numerical test or sufficient slack after the remaining losses. The remote statistics remain a separately owned argument, and the documented isolation exponent gap remains open. The earlier coarse-allowance obstruction and floor-too-early counterexample are unchanged. This packet does not claim registered H2, the root theorem, a stock-checker verdict, an upstream filing or leaderboard credit.

## First native attempt and precise repair

Run48905541287 at `f1d20918908eb83ed50c0adf34c2923c3546193d` authenticated the original extraction and passed all eight immutable dependency compiles, 92 generated axiom reports, fifteen original reports and eight independent kernel replays. The next strict compile failed only at bridge line139: `omega` did not retain the nonnegativity of a power while using the already proved geometric identity. The repair replaces that two-line tactic step by `exact Nat.le.intro (geometric_interval i j K hij hjK)`. No theorem statement, hypothesis or contract changed. Repaired source SHA256 `8a5b7a3cf387c606d8b50714e119f2af43cb16579a79af26448c11d26db71330`; a fresh full gate is pending.

The complete original failed artifact16585582596 is retained under `attempts/run-48905541287/artifact.zip`: 2,444,533 bytes, SHA256 `d7ae5ddb7183cfc763f7f775720b31e23617484af9797c7c97242583aaca1099`. Every one of its150 members was checked against the149-entry manifest plus the manifest itself. Raw metadata, exact failed diagnostics, command records, failure review and the independent source repair review accompany it. Its native main and contract stages were not run; no candidate acceptance is inferred from the successful dependency prefix.

## Accepted source and complete native receipt

[Successful run48906427315](https://github.com/tharunekam/math-work/actions/runs/48906427315), job150410394710, checked source commit `4814af0e54fb3f3e0c97651857e3084202331979`. Every one of the38 measured commands exited zero: unchanged original W96 extraction, four authenticated setup commands, and eleven strict compiles, eleven generated axiom audits and eleven independent target-module kernel replays. All106 public reports and all15 original informational reports were authenticated at their exact source positions. Every new public definition and theorem reports exactly `propext`, `Classical.choice`, and `Quot.sound`. There are no admissions or added custom axioms in the proof chain.

| Module | Source bytes / SHA256 | Native primary object bytes / SHA256 | Strict compile / kernel seconds |
| --- | --- | --- | --- |
| LowAnnularWeightBridge0366 | 8076 / `8a5b7a3cf387c606d8b50714e119f2af43cb16579a79af26448c11d26db71330` | 505704 / `11d94504b5d09db2bb7d487d9418ddb169be8828445131019d07432f776074eb` | 4.877 / 8.412 |
| LowAnnularProxyMass0366 | 8491 / `cb8a5617aafce3f8f95593492024173bdc60f7a2c8ca24e51bf879ace8a448df` | 301808 / `1ec2bd18530d2ac610cfa011969b50aa366e65746f29e0715772f5b4bae4e2c3` | 4.711 / 7.950 |
| ExpectedTypes | 3862 / `877a453df8c6ce51a91bae6556b7524e4248055e1a49f24043c3d7be1c750a40` | 32216 / `0d4fe40d382e01b8bd80f143d4c48584b6af7618502bbc4022db23422677bece` | 4.135 / 7.883 |

The exact runtime is Lean4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Every one of the nine Lake package revisions, the unmodified manifest, and the Lean, leanchecker and Lake executable hashes was checked. The source-authentication, package/runtime records and complete raw commands are retained in the packet.

The actual compile form was `lean -j1 -DElab.async=false -DwarningAsError=true --json -o MODULE.olean MODULE.lean`; generated audits use the same strict flags, and replay uses `leanchecker -v MODULE` on the corresponding real object with the exact recorded LEAN_PATH. Nested module paths and the twelve original `.olean.private`/`.olean.server` companions were preserved. No full Mathlib import-closure replay or local native run is inferred from this hosted evidence.

Original artifact16586778136: 2,740,613 bytes, SHA256 `ba33200906cabca855ea9bd84f4453b7a8dfa40cbf1e60a430467a4236bdd4af`. Its176 members comprise175 manifest entries plus the manifest itself. Every member CRC, size and SHA256, every source and real native object, every command/stdout/stderr/resource record, and all raw run/job/artifact identities were checked independently. All eleven primary objects and twelve companions remain inside the complete original `run-48906427315/artifact.zip`. The original failed artifact remains separately archived; the sole exact repair is documented above.

The independent review SHA256 is `4f657ea763e84483af68880d4a4ff9493e4ed3baf0d95f8a7605474203a98608`; the reproducible authenticator SHA256 is `8bc25f2a4064a011e6b7717ca484f64c0465908153e837ee9ad7deae3d4e65d0`. Root reviewed the authenticator and reran it successfully on the original archive. From the problem-branch checkout:

```sh
python3 -I verification/erdos1191/low-annular/session-0366/authenticate.py \
  --repo . \
  --packet verification/erdos1191/low-annular/session-0366/run-48906427315
```

This offline command authenticates the recorded hosted execution; it does not execute Lean or pretend that evidence inspection is a new compile. To perform a fresh native run, the committed dedicated workflow carries the original source/setup/check stages and immutable baseline, or reproduce its exact commands in an environment with those same pins. The historical source-only reviews and the local missing-GNU-time preflight record are retained as historical records, not current acceptance receipts.

## Released scopes and next integration work

`low_annular_prefix_proxy_0366`, `low_annular_mean_mass_0366` and `low_annular_correction_absorption_0366` are all complete, with no unfinished claim retained by this packet. The four mathematical public theorems and three exact object definitions retain their originally claimed signatures; all seven independent contracts passed.

`NUMERICAL_ASSEMBLY_REVIEW.md` separately records an explicit finite mathematical route to the next numerical test and was reviewed independently by root and both mathematical agents. Its simplified direct second-moment bound avoids a redundant shell development. That note remains an analytical handoff with no new ownership or Lean acceptance; a fresh session must audit the ledger before taking its proposed implementation scopes. The later isolation obstruction and registered H2/root remain open.
