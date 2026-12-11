# Common-denominator dyadic square bridge — session 7759

This packet verifies `lemmas/DyadicSquareBridge7759.lean`. It integrates the
finite cumulative identity with finite square telescoping, retaining the
6b31 regularity checkpoint's mathematical attribution to W96 and the prior
session 3727 work. Both imported source files are unchanged from published
commit `e10a11db3297ed41f53639df3b38ed49c047f42f`.

## Definitions and exact indexing

Fix a finite horizon `K`. Write `C_j = cumulative F j`, where the existing
dyadic module proves `C_j = sum_{r=0}^j F(r) * 2^(j-r)`.

| Definition | Exact natural-number value |
| --- | --- |
| `scaled F K j` | `F j * 2^(K-j)` |
| `through F K j` | `2^(K-j) * C_j` |
| `before F K 0` | `0` |
| `before F K (j+1)` | `through F K j` |
| `product F K j` | `(2^(K-j))^2 * (F j * C_j)` |

All uses of these values as common-denominator dyadic weights impose the
finite range `j <= K`. The before-index convention is explicit: the prefix
before `j+1` includes the term at `j`, while the prefix before zero is empty.

`scaled_prefix` proves, for `k <= K`,

`prefixSum (scaled F K) (k+1) = 2^(K-k) * cumulative F k`.

At `k=K`, this is exactly `cumulative F K`. The proof uses the previously
verified actual `List.range` sum and exact exponent factorization. The step
product is then proved equal to the explicit `product` expression above.

## Bounds ready for use

For each `j <= K`, one and two copies of `product F K j` bound

`(through F K j)^2 - (before F K j)^2`.

For a half-open index interval `[start,start+len)`, require only
`start+len <= K+1` and bounds `L <= product F K (start+i) <= U` for every
`i < len`. The module proves both additive and natural-difference forms of

`L*len <= before(end)^2 - before(start)^2 <= 2*U*len`.

The directly usable final-horizon theorem `horizon_difference_bounds`
expands every per-step premise in the original `F` and `cumulative F`.
For `start <= K+1`, if

`L <= (2^(K-j))^2 * (F j * cumulative F j) <= U`

for every `start <= j <= K`, then

`L*(K+1-start) <= (cumulative F K)^2 - (before F K start)^2`

and the same difference is at most `2*U*(K+1-start)`.

These are bounds on products already written over one common denominator.
Bounds on unscaled `F(j)*C_j` cannot be substituted without accounting for
the displayed power-of-two factor. No rational cast is used or assumed.
No monotonicity of `F`, positive length, or positive initial value is needed.
Empty intervals and zero profiles are proved explicitly.

## Exact verification

The final source is 8,671 bytes, SHA-256
`834cc1002a8f78b0894a863fde8de6b82865f94eb9cb42baed590025a5bd2c00`,
Git blob `0fdd9939989862964a7cefff698d8205a9330090`.

`verify.py` first compares both dependency sources byte-for-byte against the
published commit, then rebuilds them and this module in the private `build`
directory. All three strict synchronous Lean 4.33.1 compiles exit 0, using
compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, warnings as
errors, and both implicit-variable options disabled. All 14 new theorem
declarations have exact named axiom audits contained in `propext`,
`Classical.choice`, and `Quot.sound`. The script compares that set with the
actual source declarations.

A separate stock `leanchecker DyadicSquareBridge7759` replay exits 0 with
empty stdout and stderr. `receipt.json` binds the exact source and object
hashes, dependency revision, commands, working directory, Lean path, output
hashes and exit codes. The `native-*` files contain original raw command
and compiler/replay records. Earlier `attempt-*` output is development
history; the final `native-*` packet is the acceptance evidence.

`objects.zip` losslessly preserves the three actual compiled objects;
`objects.json` records the archive and every member's hash. Source copies
under `build` are byte-identical staging inputs, not alternative statements.

Run from the problem worktree:

```sh
python verification/erdos1191/regularity/session-7759/bridges/dyadic-square/verify.py
```

This is a finite arithmetic integration. Registered H2, rational/Finset
instantiation, asymptotic profile consequences and the Sidon impossibility
argument remain separate. No existing upstream PR or publication scope is
modified by this packet.
