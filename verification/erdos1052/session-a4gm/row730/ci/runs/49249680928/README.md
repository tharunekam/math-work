# Exact original row730: successful compile and target replay

Session: sess-20261214-0603-a4gm.
Run: https://github.com/tharunekam/math-work/actions/runs/49249680928
Job: 151516311342.
Control head: eb0661780ad2e035482af7a8e5100fae5c09dafc.
Candidate: 8e2b6e47da475ec4464b8caba149bbee9f53c434.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.

All 45 strict Lean compiles, 45 independent target-only native kernel replays
and the exact compiler version check passed: 91 proof-tool gates.
All 32 complete-cursor edges passed, retaining 901 actions, including
3 terminal actions after 898 encoded instructions. Exactly 41 named axiom
reports contain only the permitted standard axioms.

Independent literal ExpectedTypes contracts prove the original table position
at ordinary index 283, exact original numeric Boolean acceptance for base 10853
with the unchanged full certificate, and original semantic closure. This proves
this one exact original row.

Every text payload under result/ is preserved byte-for-byte. All 196 exported
files were reconstructed from 202 ordered chunks and independently checked for
exact length and SHA-256. The final receipt is result/receipt.json, SHA-256:
e1692560648ab24eed592a995c68ea34758070d3e9de54af2d49328fe84324f3.
All source/object digests, exact compiler/checker commands and stdout/stderr
contracts match the fixed gate. All proof exits are zero; no timeout, RSS guard
or stderr output occurred.

The driver took 97.4901795 seconds. Maximum sampled process-group RSS for
one command was 942808 KiB; recorded compiler/checker overlap never exceeded
2. The original resource bounds remain unchanged.

Artifact 16733362381 contains native objects and RSS samples, 4270788 bytes.
Its ZIP digest is explicitly GitHub-API/log-reported:
sha256:53dad5014101d69768b303211c8a94d393d0d78c591216f1ee0766add8bf97d7.
ZIP/native object bytes were not independently downloaded by this reviewer.
The actual run used target-only replay without --fresh and separately rebuilt
and replayed every non-core import.

No official stock checker, registered H3 or root theorem completion is claimed.
This archive changes no workflow control or Lean proof source.
