# W21 targeted Rule30 boundary continuation

This standalone research packet checks four modules and 26 exact theorem
signatures: five local-energy lemmas, eleven finite-prefix classification lemmas,
three new generic iteration bridges, and seven new six-return-conditioned energy
lemmas. The first sixteen declarations are dependencies; the latter ten form the
new milestone. The previous seven-module run `47293537206` passed all 39 of its
requested signature and axiom checks. Unrelated witness, front-certificate and
seed-support modules are not repeated in this continuation.

The finite certificate is a 120-bit seed with ten specified black return states
and an eight-bit prefix extension after four returns. For every block length and
all nonnegative weights depending on index parity, its block energy cannot
strictly decrease at every six-return-admissible row. The result excludes this
particular energy strategy. It is not an infinitely surviving orbit or a proof
of the full Rule30 conjecture.

## Exact runtime and acceptance

Formal Conjectures is pinned to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, using its actual
`FormalConjectures.Other.Rule30` module. Lean is 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; the exact compiler binary, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and all nine dependency revisions are
checked. No sponsor Lean 4.35 module is imported.

Every requested theorem must compile and match an independently explicit type.
The generated audit guard binds each printed axiom report to a fresh nonce and
the exact Lean JSON filename, line, column and severity. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. The canonical full-root type
identity guard is retained; it does not prove the root theorem. Any dependency
on a canonical open placeholder would introduce `sorryAx` and fail its audit.

The all-or-nothing acceptance rule is unchanged. Complete raw stdout/stderr,
commands, exit statuses, generated guards, input bytes, compiler identity,
before/after source and dependency identities, resource observations and receipt
checksums are preserved. Every result retains `full_target_proved: false`,
`official_oma_verdict: null`, and `upstream_merged: false`.

## Bounded resource settings

The pure canonical import exceeded `-M6144` in run `47290073092`; that preserved
diagnostic is not repeated. Compiler memory is capped at the smaller of
12,288 MiB and measured host/cgroup capacity minus 1,536 MiB. Each candidate has
a 300-second limit. Only declaration header/value trace classes are enabled;
the general nested-trace threshold exceeds that wall limit.

Only `W21Rule30.SixReturnEnergyObstruction` receives additional resource settings
`maxRecDepth=100000` and `maxHeartbeats=2000000`, as exact positive integers in the
manifest. Their definitions were read at the pinned compiler commit and are
recorded in the provenance file. Source-level options, native decision tactics,
custom axioms and kernel-trust options remain prohibited. No other per-module
options are accepted.

The driver retains a 4,200-second total budget, a 90-minute workflow timeout,
read-only permissions and immutable action pins. Only the owned worker branch
and verification input paths trigger the workflow. Completed receipts belong
in sibling run-ID directories. Local preflight is not Lean acceptance of the
new continuation.
