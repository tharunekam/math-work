# Exact original row741 CI gate

Session: sess-20261214-0603-a4gm.

This is an inactive review package. The workflow excludes its review branch, and
launch.json has enabled=false. Root activates only the concrete reviewed controls.

## Immutable row and complete witnesses

Candidate: 724e5d0a645541796c594ba8f948dbccfd1c519e.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original source: lemmas/E1052H3Ced9/remaining/CellOrdinary18481.lean.
Original source SHA-256: dfe6352291b4f71b6dc50f49c069dd03bb32541b66a79253c755bf680d694699.
Claim: 828505d431338cb8d8848fcdb7339e8a017a569c.

Packet row741 is ordinary-table index 589, base 18481, cut exponent 47.
The original full certificate and proposition are unchanged. The packed initial
word is the original cell shifted right by7 bits.

Actual generation produced 33 complete cursor literals and 32 edges.
The exact fuel partition is 29 × 32 + 1 × 30 + 2 × 1 = 960 actions.
There are 958 encoded instructions and 2 terminal zero-word actions.
At c030, the word is zero and 2 pending states remain.
The final cursor is c032 = ([], 0). The emitted literals remain untrusted
until every full-field cursor equality is kernel checked.

## Required gates

Require 45 strict compiles, 45 independent target-only native kernel replays,
and the exact compiler version check: 91 proof-tool gates.
Require exactly 41 named axiom reports:3 inherited scanner reports,
6 final/literal contracts, and 32 complete-cursor edge reports.
Only propext, Classical.choice and Quot.sound are permitted.

All eight common sources remain unchanged. The composition import stays
lemmas.E1052SessionA4gm.Row696.Composition with SHA-256
24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5.
The new assembly fully qualifies those existing helpers.

normalized-inverse-diff.json lists26 exact anchored substitutions. Reversing them
and the row labels reproduces the successful row696 driver byte-for-byte:
190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0.
Changes are restricted to row identities/paths, immutable source pins, actual
counts/fuel/cursor positions, and division across the same two segment workers.

## Limits, evidence and scope

The pinned release archive installs Lean4.33.1 commit819816b2, SHA-256
890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235.
Canonical formal-conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53
and Mathlib0df444a360eaa60ab8c11dca51a86af692955474 remain fixed.
Latest successfully checked upstream provenance:46b1bd83fcfcf3fc6d38b3858ffcad5913362623,
catalog blob10e6e697b302cac7a54d10e514cf5295230a034a, pinning the same canonical commit.
This pure Init closure needs no Mathlib cache.

Use an initially empty isolated object root. Compile/replay common sources
sequentially, then at most two segment workers, then assembly/contracts/audit.
Limits remain1800MiB Lean heap,2200MiB process-group RSS,300seconds per command,
2400seconds per driver and45minutes per job. Every actual command, exit,
stdout/stderr and RSS sample is preserved. All source and object hashes are
rechecked. Failures preserve evidence and cannot produce an accepted receipt.

Native Python AST and YAML syntax checks passed for these exact controls.
syntax-receipt.json preserves their actual exit and input hashes. These are
syntax checks, not a Lean proof run. Native replay is target-only without
--fresh; every non-core import is rebuilt and independently replayed in the run.
Independent literal contracts cover the original table position, exact original
numeric Boolean acceptance and original semantic closure. No official stock
checker, registered H3 or root theorem completion is claimed.
