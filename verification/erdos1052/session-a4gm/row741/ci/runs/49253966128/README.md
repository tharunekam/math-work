# Exact original row741: successful compile and target replay

Session: sess-20261214-0603-a4gm.
Run: https://github.com/tharunekam/math-work/actions/runs/49253966128
Job: 151530799483.
Control head: 9f5fa16e461f6443f0672ad16802ae90a12446ea.
Candidate: 724e5d0a645541796c594ba8f948dbccfd1c519e.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.

All 45 strict Lean compiles, 45 independent target-only native kernel replays
and the exact compiler version check passed: 91 proof-tool gates.
All 32 complete-cursor edges passed, retaining 960 actions, including
2 terminal actions after 958 encoded instructions. Exactly 41 named axiom
reports contain only the permitted standard axioms.

Independent literal ExpectedTypes contracts prove the original table position
at ordinary index 589, exact original numeric Boolean acceptance for base 18481
with the unchanged full certificate, and original semantic closure. This proves
this one exact original row.

Every text payload under result/ is preserved byte-for-byte. All 196 exported
files were reconstructed from 202 ordered chunks and independently checked for
exact length and SHA-256. The final receipt is result/receipt.json, SHA-256:
bd8b394cb075e6df3fc424da1506785199152b41cf5c749e4ba4e9976664bf5c.
All source/object digests, exact compiler/checker commands and stdout/stderr
contracts match the fixed gate. All proof exits are zero; no timeout, RSS guard
or stderr output occurred.

The driver took 88.68814598099999 seconds. Maximum sampled process-group RSS for
one command was 867268 KiB; recorded compiler/checker overlap never exceeded
2. The original resource bounds remain unchanged.

Artifact 16734288499 contains native objects and RSS samples, 4292420 bytes.
Its ZIP digest is explicitly GitHub-API/log-reported:
sha256:a8437a7839755b06b7040f46215ffc07fa4ed7bc09bcf22608d5846ffa2a1c1d.
ZIP/native object bytes were not independently downloaded by this reviewer.
The actual run used target-only replay without --fresh and separately rebuilt
and replayed every non-core import.

No official stock checker, registered H3 or root theorem completion is claimed.
This archive changes no workflow control or Lean proof source.
