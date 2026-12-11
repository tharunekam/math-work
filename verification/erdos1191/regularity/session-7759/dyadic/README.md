# Finite dyadic shell identity — session 7759

This packet verifies `lemmas/DyadicShellIdentity7759.lean`, the exact finite
common-denominator form of identity (2) from the released regularity note of
`sess-20261209-0816-mean-6b31`. The mathematical framework and attribution to
W96, session 6b31, and the prior session 3727 work are preserved in the source.

The definitions are natural-number recurrences:

| Quantity | At zero | At k + 1 |
| --- | --- | --- |
| `cumulative F` | `F 0` | `2 * cumulative F k + F (k + 1)` |
| `shell F` | `F 0` | `2 * shell F k + (F (k + 1) - F k)` |

The source proves the actual `List.range` finite-sum interpretations:

- `cumulative F k = sum_{j=0}^k F(j) * 2^(k-j)`.
- `shell F k = F(0) * 2^k + sum_{j=0}^{k-1} (F(j+1)-F(j)) * 2^(k-j-1)`.

The second displayed sum is encoded with exponent `k - (j + 1)`, so the
finite range and natural subtraction are explicit. Both sum identities hold
for every natural-valued input sequence, with subtraction understood in Nat.

If `F(j) <= F(j+1)` for every `j < k`, then

`2 * shell F k = cumulative F k + F k`.

This proves the requested scaled form of `2 W_k = T_k + a_k` and its two-sided
bounds. The upper bound `shell F k <= cumulative F k` is proved even without
monotonicity. The lower bound uses the nondecreasing hypothesis. The zero
profile, equality at the initial horizon, monotone scaled recurrences, and
the equivalence of zero shell/cumulative values under monotonicity are
included. No positive starting count is assumed.

## Native verification

The exact final source has:

- SHA-256: `f2dfae58cdc9171bd3ae6766e64e5438c44caf5098cfe68f3ebe394d685499a3`.
- Git blob: `29e85b3b5d037d3148192426fa0a17759300ebae`.
- Size: 8,904 bytes.

`verify.py` compiles with stock Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with warnings as errors and both
implicit-variable options disabled. The strict compile exits 0, with empty
stderr. All 23 theorem declarations have exact named axiom reports, each
contained in `propext`, `Classical.choice`, and `Quot.sound`.

A separate stock `leanchecker DyadicShellIdentity7759` invocation replays the
compiled module and exits 0 with empty stdout and stderr. `receipt.json`
records the exact command arguments, working directory, Lean search path,
compiler identity, source/object hashes, declaration audits and exit codes.
The `native-*.stdout`, `native-*.stderr`, and `native-*.command.json` files
are the raw records. `attempt-02.*` is an earlier successful development
compile before the final docstring and comprehensive audit additions; only
the final native receipt binds the source hash above. `Probe.lean` was a
read-only declaration-name probe and is not part of the theorem module.

Run from the problem worktree:

```sh
python verification/erdos1191/regularity/session-7759/dyadic/verify.py
```

This proves a finite arithmetic support result. It does not prove registered
H2, nonexistence of a regular critical Sidon profile, or the canonical
Finset/rational instantiation. No upstream submission or existing PR change
is part of this packet.
