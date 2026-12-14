# Exact original row696: successful compile and target replay

Session: sess-20261214-0603-a4gm.
Run: https://github.com/tharunekam/math-work/actions/runs/49234332540
Job: 151465468235.
Control head: 7abd5f501931eede65cc762793fdd7e5a9e49f9b.
Candidate source: 09ccdd3ccdd4555a4adcddbf3d36eba887226d6a.
Original verifier/certificate: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.

All 46 strict Lean compiles, 46 independent target-only native kernel replays
and the exact compiler version check succeeded. All 33 complete-cursor edges
were checked, including seven actions after the packed word becomes zero.
The total action count is 812. The six named final/literal contract reports,
33 segment reports and three unchanged scanner reports contain only standard
axioms, for exactly 42 reports.

The literal ExpectedTypes module verifies the original table position, exact
original numeric Boolean acceptance and semantic closure for ordinary base 18593.
The original certificate is unchanged. This proves this one original row.

All 200 text payloads under result/ were reconstructed byte-for-byte from 206
ordered job-log export chunks, then checked independently for exact length and
SHA-256. The unchanged final receipt is result/receipt.json; its SHA-256 is
fc5b3261abbd7d2690a78bf6a18b6d15ffdf84844276629698128e6217bdd08f.
The recorded source and object digests agree with the fixed source manifest
and emitted export manifest. The commands, full streams and compiler version
are preserved exactly. The original failed run 49233087245 remains separate.

The driver took 91.605151069 seconds. The maximum sampled process-group RSS for
one command was 883680 KiB; recorded compiler/checker overlap never exceeded 2.
No timeout, memory guard, warning, stderr output or nonzero proof exit occurred.

The complete native objects and RSS samples are in Actions artifact 16726816830,
4402940 bytes. Its zip SHA-256 is GitHub-API/log-reported:
0ad65ec3072d7383d9d506cefe1b0bedf78835c6f18156cffd555be378e3a6ee.
Zip bytes and native object bytes were not independently downloaded by this
reviewer. This receipt records each actual target-only native replay, without
--fresh; every non-core import was rebuilt and replayed in the same run.

This is not an official stock checker receipt and does not prove the registered
H3 or the root Erdos1052 theorem. No workflow controls or proof sources are
changed by this evidence archive.
