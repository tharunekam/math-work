# Exact original row714 CI gate

Session: sess-20261214-0603-a4gm.
The concrete controls reviewed atf362301c10b23067f28d4aabd6737209011e00d9 are now active on the shared
problem branch after independent source, driver and workflow review.
Actual complete-row verification passed in run49245387370/job151501884373.
All83 proof-tool gates and37 named reports passed. This row is
PROVED/RELEASED; complete raw evidence and independent reconciliation are under
runs/49245387370/. See ../HANDOFF.md for exact integration statements.

Candidate 635bfe5005fb22dc6d78a3058f899c1cf52f2279 pins all finite proof sources.
The original verifier and CellOrdinary9277 remain at
61fa3e91347285df3e135ed9ecc204f34b9a0f56. This is packet row714, ordinary
index 227, base 9277 and cut exponent 48. Every source has an exact byte count and
SHA-256 in manifest.json; the original certificate source hash is
1ee954aefec7b3509ee4db7ae934e95bd0528efe15cefda698f1332b274d1031.

Actual native generation produced 29 complete cursor witnesses and 28 edges:
25 segments of fuel 32, one of fuel 23 and two of fuel 1, totaling 825 actions.
The packed certificate has 823 encoded instructions. At c026 the word is zero
and 2 pending states remain; c028 is exactly the empty worklist and word zero.
These generated literals are untrusted until the kernel checks every full-field
edge. The original proposition is unchanged.

## Required gates and unchanged dependencies

The gate requires 41 strict compilations, 41 independent target-only native
kernel replays and the exact compiler version check: 83 proof-tool gates.
It requires 37 exact ordered standard-axiom reports: three inherited scanner
reports, six final/literal contracts and 28 edge reports. Only propext,
Classical.choice and Quot.sound are permitted.

The eight generic modules are unchanged. In particular the composition module
remains lemmas.E1052SessionA4gm.Row696.Composition, SHA-256
24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5.
There is intentionally no Row714.Composition. The new assembly qualifies the
existing generic helpers while its row-specific declarations use Row714.

normalized-inverse-diff.json lists every exact substitution from successful
row696 driver 190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0.
Reversing those substitutions reproduces that source byte-for-byte. The changes
are the row identity and paths, immutable pins, actual counts and fuel partition,
and division of the actual segment list across the same two workers.

## Resources, receipts and scope

Common modules run sequentially, then two segment workers each run one compiler
or checker at a time. Assembly, independent literal contracts and axiom audit
follow only after every segment passes. Limits remain 1800 MiB Lean heap,
2200 MiB process-group RSS, 300 seconds per command, 2400 seconds per driver
and 45 minutes per job. The object directory begins empty. All sources and
native objects are hash-bound and rechecked at completion.

Every command, actual exit, full stdout/stderr and RSS sample is retained.
Always-export and upload steps preserve successful or failed evidence. The
independent literal contracts cover the original table position, exact original
numeric Boolean acceptance and original semantic closure. Partial execution
cannot produce an accepted receipt.

The archive-verified Lean 4.33.1 compiler, canonical formal-conjectures 9097e2f9
and Mathlib 0df444a3 pins are unchanged. These sources import only the pinned Init
closure, so no Mathlib cache is needed. The latest recorded upstream provenance
is e9522eadebefd4211d320bbb841b3207cdaea349/catalog blob
10e6e697b302cac7a54d10e514cf5295230a034a, still pinning
formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

Native Python AST and YAML syntax checks passed for these exact controls; their
actual exit and input hashes appear in syntax-receipt.json. That syntax check
is not a Lean proof run. The exact original row subsequently passed every required gate. Native
replay is target-only, without --fresh; every non-core dependency is independently
rebuilt and replayed within the same run. No official stock checker, registered
H3 or root theorem result is claimed.
