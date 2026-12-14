# Exact original row714: successful compile and target replay

Session: sess-20261214-0603-a4gm.
Run: https://github.com/tharunekam/math-work/actions/runs/49245387370
Job: 151501884373.
Control head: ba0336bcc4d36fd7c5a658c4543129edc1bc81d8.
Candidate: 635bfe5005fb22dc6d78a3058f899c1cf52f2279.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.

All 41 strict Lean compiles, 41 independent target-only native kernel replays
and the exact compiler version check passed: 83 proof-tool gates.
All 28 complete-cursor edges passed, retaining 825 actions, including
2 terminal actions after 823 encoded instructions. Exactly 37 named axiom
reports contain only the permitted standard axioms.

Independent literal ExpectedTypes contracts prove the original table position
at ordinary index 227, exact original numeric Boolean acceptance for base 9277
with the unchanged full certificate, and original semantic closure. This proves
this one exact original row.

Every text payload under result/ is preserved byte-for-byte. All 180 exported
files were reconstructed from 185 ordered chunks and independently checked for
exact length and SHA-256. The final receipt is result/receipt.json, SHA-256:
2a0bb95881b8fece9a96542cbd7ecc4e05cb5c6580afe860cbe3997de9ddddcc.
All source/object digests, exact compiler/checker commands and stdout/stderr
contracts match the fixed gate. All proof exits are zero; no timeout, RSS guard
or stderr output occurred.

The driver took 100.924938648 seconds. Maximum sampled process-group RSS for
one command was 884460 KiB; recorded compiler/checker overlap never exceeded
2. The original resource bounds remain unchanged.

Artifact 16732130735 contains native objects and RSS samples, 4316961 bytes.
Its ZIP digest is explicitly GitHub-API/log-reported:
sha256:45213cf23dba4eb8003dae358a541607daa12fe5b75bbe8b85c6ab0718226966.
ZIP/native object bytes were not independently downloaded by this reviewer.
The actual run used target-only replay without --fresh and separately rebuilt
and replayed every non-core import.

No official stock checker, registered H3 or root theorem completion is claimed.
This archive changes no workflow control or Lean proof source.
