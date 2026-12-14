# Row696 run 49233087245: preserved failed verification

Session: sess-20261214-0603-a4gm. Run head: fd9c89287dbb25e676e7acb9847ea61ee02181f8.

The exact Lean installation, source binding and first three strict compile/native replay
pairs passed. The next PackedWorklist compilation exited 0 but emitted its three
existing #print axioms reports. The driver expected empty stdout for that module
and failed closed. This run proves no complete row acceptance.

Everything under result/ is an unchanged text payload reconstructed from the job's
export lines. Its SHA-256 was independently recomputed and matched the emitted
hash. The original receipt's 39-report contract and failed status are preserved.
Native object bytes remain in the uploaded Actions artifact; they were not downloaded
by this reviewer. The artifact zip digest is explicitly GitHub-API-reported.

The narrow proposed repair is to validate the three inherited theorem names using
the existing standard-axiom parser and require 42 total reports. All 46 strict
compilations, 46 target-only replays, exact version check, proof sources and resource
limits remain required. No workflow controls were modified in this evidence commit.
