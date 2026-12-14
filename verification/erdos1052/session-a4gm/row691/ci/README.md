# Exact original row691 CI gate

Session: sess-20261214-0603-a4gm.
The concrete gate reviewed at6edc090942a8915874f8db50581ad2d1395cd464 is now
activated on the shared problem branch. Root independently reconstructed the
successful baseline driver by reversing all documented substitutions, and both
independent reviewers found no blocker. Actual complete-row verification passed in run49239405835/job151481994703.
All40 compiler/native pairs, the version gate and36 named reports passed;
row691 is PROVED/RELEASED. The full raw packet and independent reconciliation
are under runs/49239405835/. Receipt SHA256:
895f449fbd823cda3c9aa8e2914014863e95f1c95ad873042e3e81246d80cf88.

The proof candidate is pinned at 50871ae385811b35a0f5785ba540f3d429029110.
The original verifier and CellOrdinary18341 certificate are pinned at
61fa3e91347285df3e135ed9ecc204f34b9a0f56. The exact row is packet 691,
ordinary index 581, base 18341, cut exponent 52. Native witness generation emitted
28 complete cursors and 27 segments, consuming 724 encoded instructions and four
terminal actions after the word becomes zero: 728 actions in total.
The fuel partition is 22×32+20+4×1. At c023 the word is 0 and four pending states
remain; the exact final cursor is c027=([],0).

## Required proof gates

The inventory contains 8 unchanged generic modules, Binding and Checkpoints,
27 segment modules, Accepted, independent literal ExpectedTypes and SegmentAxioms:
40 strict compilations and 40 independent target-only native kernel replays.
The exact compiler version check gives 81 required proof-tool gates.
Three inherited scanner reports, six final/literal contract reports and 27 edge
reports must match their exact ordered names and contain only the standard axioms
propext, Classical.choice and Quot.sound: 36 reports altogether.

The unchanged generic module is
lemmas.E1052SessionA4gm.Row696.Composition, pinned to SHA-256
24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5.
There is intentionally no Row691.Composition. All new row-specific modules and
axiom names use Row691. The candidate assembly explicitly qualifies the existing
Row696 composition helpers.

The verified row696 driver 190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0
is the baseline. normalized-inverse-diff.json records every exact row-specific
substitution and verifies that reversing them reconstructs that baseline byte
for byte. Compiler/checker commands, archive/version checks, source/object
binding, named-axiom parsing, failure handling and resource limits are unchanged.

## Bounds, evidence and scope

Common modules run sequentially, then at most two independent segment workers.
Within a worker, compilation and native replay are sequential. Final assembly,
literal contracts and axiom audit run only after every edge succeeds.
Limits remain 1800 MiB Lean heap, 2200 MiB process-group RSS, 300 seconds per command,
2400 seconds for the driver and 45 minutes for the job. Sources and native objects
start in a new isolated directory. Every native object is source-hash-bound,
independently target-replayed and hash-checked again at completion.

The gate exports actual commands, complete stdout/stderr, source/object hashes
and RSS samples on success or failure. It never treats partial execution as row
acceptance. The original numeric Boolean, original table position and original
semantic closure are restated literally in ExpectedTypes.

The exact official Lean 4.33.1 archive, compiler commit 819816b2 and canonical
formal-conjectures 9097e2f9 / Mathlib 0df444a3 pins are unchanged. Root freshly
read upstream e9522eadebefd4211d320bbb841b3207cdaea349 data/catalog.json
(blob 10e6e697b302cac7a54d10e514cf5295230a034a); it still pins
formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
These pure Init sources require no Mathlib cache.

Native Python AST and YAML syntax/schema checks passed for these exact controls;
syntax-receipt.json records their input hashes and actual exit 0. This is not
a Lean proof run. Prepared source and untrusted witness statuses remain until
the actual proof gate succeeds. Target-only replay does not use --fresh;
every non-core dependency is separately rebuilt and replayed in the same run.
No official stock checker, registered H3 or root theorem completion is claimed.
