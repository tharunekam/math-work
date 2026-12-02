# Archive inventory and source integrity — 2026-12-02

**Destination:** \`tharunekam/math-work\`, branch \`handoff/oeis-a354457-master-checkpoint-20261202-2208z\`.

Before this update, GitHub readback confirmed the branch head \`085c85b559c901f1ac6fdd62714516b258b82cb0\`, whose direct tree was \`53acecfff21c52c6052f0e909893f68e64f5dddd\`. The below inventory gives the observed original Git blob IDs and archived file sizes at that head. On the current successor commit, the original content files should retain their blobs. The README was intentionally updated and the portable prompt and inventory added.

| Path | Bytes observed | Git blob SHA-1 observed | Status |
| --- | ---: | --- | --- |
| \`oeis-a354457/proofs/oeis-a354457.lean\` | 40,470 | \`80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3\` | Full original checked Lean source, present |
| \`oeis-a354457/HANDOFF.md\` | 13,031 | \`6af453a50c3f78decc035284789c4336d08c4311\` | Detailed previous handoff, present |
| \`oeis-a354457/PAPER.md\` | 10,299 | \`a579365bc5e02eaefc7a94ea2f3672f104355932\` | Full mathematical paper, present |
| \`oeis-a354457/PR_BODY.md\` | 12,786 | \`6b2ffca54d36e6a7289d51273d1a1a996843264b\` | Official \`[batch]\` proposal body, present |
| \`oeis-a354457/RECOVERY_CHECKPOINT.md\` | 55,430 | \`cdfa2902b52815fc67b8aa2e990564a25af8bf4e\` | Full checkpoint including redundant proof, present |
| \`AGENT_HANDOFF.md\` | 18,133 | \`29abc845be6fdb8a5af02b4b1a3cec1351e3103c\` | Most detailed earlier execution checklist, present |
| \`STATE_SNAPSHOT.json\` | 3,067 | \`d23765363a36cc0d359aa27b0bedf0e238e8d51c\` | Machine-readable state, present |
| \`OTHER_RESEARCH_LANES.md\` | 3,435 | \`f785f8a9e40c50087a60c5a61342e36c53fa04d7\` | Other research context, present |
| \`PROMPT_FOR_NEXT_DEVICE.md\` | new | verify current tree | Full portable prompt, deliberately added now |
| \`README.md\` | changed | verify current tree | New-device entry point, deliberately updated now |
| \`ARCHIVE_INVENTORY.md\` | new | verify current tree | This inventory, deliberately added now |

**Independent source checksum:** archived 40,470-byte Lean file's *expected* SHA-256 is \`106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d\`. Original checker and reviewer were run in a different runtime. At original run the unmodified \`tools/check.sh\` exited zero and accepted the exact theorem, December 2, 2026 at 11:56:44 UTC. The public recovery comment has a second full copy: https://github.com/tharunekam/open-math-agents/pull/19#issuecomment-7346013785 .

### What could NOT be transferred from the old runtime

The old local workspace \`/workspace/scratch/cc189d4ca660/open-math-agents/research/oeis-a354457-20261202/\` is **not mounted here**. The archived GitHub branch therefore does **not** contain the physical raw checker report (historical SHA-256 \`85a56ed7516368a574ed0bda8040b5cba5eea322e121375c90c8078b54d705e4\`), physical independent audit report (historical SHA-256 \`0ceadd546d4f0c4e49715c7d2a3db96ab05934b257755aacbcb37ee66ecc79cb\`), all 91 historic local artifacts, or the 11,752-byte private clean-commit bundle. File paths and hashes remain documented; retrieve independently if available or reverify honestly in a clean environment.

**No publication claim**: math-work commits preserve research only. A valid upstream PR, explicit batch per-file acceptance, canonical merge, and site credit must all be observed separately. Until then, report them as pending or unknown.
