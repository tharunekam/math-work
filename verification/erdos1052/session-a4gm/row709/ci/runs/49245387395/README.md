# Exact original row709: successful compile and target replay

Session: sess-20261214-0603-a4gm.
Run: https://github.com/tharunekam/math-work/actions/runs/49245387395
Job: 151501884893.
Control head: ba0336bcc4d36fd7c5a658c4543129edc1bc81d8.
Candidate: 635bfe5005fb22dc6d78a3058f899c1cf52f2279.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.

All 43 strict Lean compiles, 43 independent target-only native kernel replays
and the exact compiler version check passed: 87 proof-tool gates.
All 30 complete-cursor edges passed, retaining 811 actions, including
4 terminal actions after 807 encoded instructions. Exactly 39 named axiom
reports contain only the permitted standard axioms.

Independent literal ExpectedTypes contracts prove the original table position
at ordinary index 289, exact original numeric Boolean acceptance for base 10993
with the unchanged full certificate, and original semantic closure. This proves
this one exact original row.

Every text payload under result/ is preserved byte-for-byte. All 188 exported
files were reconstructed from 193 ordered chunks and independently checked for
exact length and SHA-256. The final receipt is result/receipt.json, SHA-256:
c695cb0e0fcd3757b6659346b3df8b76262fca5d1bf4823955cc4c24bf07a78f.
All source/object digests, exact compiler/checker commands and stdout/stderr
contracts match the fixed gate. All proof exits are zero; no timeout, RSS guard
or stderr output occurred.

The driver took 97.86983659000003 seconds. Maximum sampled process-group RSS for
one command was 941176 KiB; recorded compiler/checker overlap never exceeded
2. The original resource bounds remain unchanged.

Artifact 16730774623 contains native objects and RSS samples, 4268840 bytes.
Its ZIP digest is explicitly GitHub-API/log-reported:
sha256:b380763a826687859c02c88829b9b0620a1d174ae556e69343c6236da14749c4.
ZIP/native object bytes were not independently downloaded by this reviewer.
The actual run used target-only replay without --fresh and separately rebuilt
and replayed every non-core import.

No official stock checker, registered H3 or root theorem completion is claimed.
This archive changes no workflow control or Lean proof source.
