# Exact original row729: successful compile and target replay

Session: sess-20261214-0603-a4gm.
Run: https://github.com/tharunekam/math-work/actions/runs/49249680828
Job: 151516310451.
Control head: eb0661780ad2e035482af7a8e5100fae5c09dafc.
Candidate: 8e2b6e47da475ec4464b8caba149bbee9f53c434.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.

All 47 strict Lean compiles, 47 independent target-only native kernel replays
and the exact compiler version check passed: 95 proof-tool gates.
All 34 complete-cursor edges passed, retaining 905 actions, including
5 terminal actions after 900 encoded instructions. Exactly 43 named axiom
reports contain only the permitted standard axioms.

Independent literal ExpectedTypes contracts prove the original table position
at ordinary index 165, exact original numeric Boolean acceptance for base 7537
with the unchanged full certificate, and original semantic closure. This proves
this one exact original row.

Every text payload under result/ is preserved byte-for-byte. All 204 exported
files were reconstructed from 210 ordered chunks and independently checked for
exact length and SHA-256. The final receipt is result/receipt.json, SHA-256:
00ea65c06fb3cd64f61c437666320276bcfbc972aa31b8f7249409b3191f7607.
All source/object digests, exact compiler/checker commands and stdout/stderr
contracts match the fixed gate. All proof exits are zero; no timeout, RSS guard
or stderr output occurred.

The driver took 94.52248009100003 seconds. Maximum sampled process-group RSS for
one command was 903664 KiB; recorded compiler/checker overlap never exceeded
2. The original resource bounds remain unchanged.

Artifact 16732916811 contains native objects and RSS samples, 4277208 bytes.
Its ZIP digest is explicitly GitHub-API/log-reported:
sha256:b27c53c1f94c73a1f11f87b50c5801fc3e68cc7fb2728075c2fceb060aa23693.
ZIP/native object bytes were not independently downloaded by this reviewer.
The actual run used target-only replay without --fresh and separately rebuilt
and replayed every non-core import.

No official stock checker, registered H3 or root theorem completion is claimed.
This archive changes no workflow control or Lean proof source.
