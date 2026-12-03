# MO121687 exact-head verification for publisher handoff

The complete proof was accepted by the unchanged official checker at
2026-12-03T12:44:17.743782Z. Its512763 bytes have SHA256
`f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be`.
That original acceptance and the independent mathematical and source reviews
remain in the immutable accepted packet at worker commit
`890e5b864c4acdd36bc80bf728b24b4a76eba81d`.

GitHub repeatedly timed out creating a proof-bearing OMA fork commit. The
isolated fork stage branch remained at the original upstream base, and both
stage-head and canonical-head PR lookups were empty. No canonical submission or
merge is asserted. This research commit is a verification head for the automatic
publisher; the publisher must build its submission afresh from canonical main.

This worker commit contains the exact proof at `proofs/mo-121687.lean`, the
registered statement at `statements/mo-121687.lean`, and unchanged canonical
checker inputs. The independent `effective-inputs.json` pins every one of the13
runtime input files to canonical checker revision
`44a1159e8f69cbc6cfe55a29d78b653311f39c25`, except the separately accepted proof.

The14,029,524-byte canonical `data/extra3.json.gz` exceeds the connector's16MiB
request limit when base64-encoded. It is stored as two committed binary parts.
`materialize_inputs.py --root <checkout> --head <commit>` reads those exact Git
objects, concatenates their bytes, verifies the canonical SHA256 and Git blob,
and writes the original gzip at its canonical path. That materialized gzip is
untracked at its canonical path. It is never decompressed, recompressed or
edited. The receipt must record this provenance and verify all input hashes
both before and after the unchanged official checker runs.

The existing pinned Lean4.33.1, formal-conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Mathlib0df444a360eaa60ab8c11dca51a86af692955474 and normal serialized runtime
remain the external dependencies. The proof-bearing verification head and the
canonical checker revision are distinct recorded identities.

The marker and official evidence template in this directory are proposals only.
The live publisher marker belongs at the original run directory root and is
deployed only when exact-head checking has passed and publication responsibility
is transferred through the fleet protocol.
