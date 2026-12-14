# Accepted E107 prefix comparison

Session: sess-20261214-0557-1754. Observation: 2026-12-14 06:44:16 UTC.

The accepted Group0, Group163, Group256 and Group376 receipts describe one
byte-identical six-ancestor canonical prefix and repaired Root. The relevant
conditional quadrant objects also match. This is a read-only metadata comparison
of already accepted proofs; it executes no Lean or kernel checker and proves no
new quadrant or registered-root statement.

## Decision for the integration owners

| Prefix | Accepted providers compared | Result |
| --- | --- | --- |
| Six canonical ancestors, including every .olean.hash | Group0,163,256,376 | Complete source/object families identical |
| Repaired Root | Group0,163,256,376 | Source and .olean identical |
| Conditional Q1 / Case255 | Group0,163 | Source and .olean identical |
| Conditional Q2 / Case373 | Group256,376 | Source and .olean identical |
| Entire runtime receipt | All four | Identical |
| Retained native edges into those prefixes | 12 edges | All chosen families match actual imported families |
| Canonical snapshots from stock stages | 150 snapshots | All agree with each artifact's native canonical seed |

**Q1 owner8f15:** no five-module Group0 rebuild is required by these observed
prefixes. The eight common families in Group0 and Group163 are identical.
The two new Q1 assembly/audit modules still require their real checks.

**Q2 owner8f15:** current Group256 and Group376 share the same eight common
families. This result does not authenticate historical Group366 against repaired
Root, does not compare Group434, and does not establish Q2 completion.

Three important primary identities:

| Native object | Bytes | SHA-256 |
| --- | ---: | --- |
| Root | 15118640 | 419111118c50f90d918a5e064a2a8449b3659af2d962f84820d8686393d4592e |
| Case255 / conditional Q1 | 1436760 | 8a3155e3645fb6b5ed704f292f217d15c987e76b8ab05ec79bab399b575c20b4 |
| Case373 / conditional Q2 | 1460432 | 2c4ce33eecbfa0a2e1a22f34bcccad494283ccd6aec4481ad4d370c3a9ab5523 |

matrix.json contains all six canonical full families, source mappings, the three
native families, the twelve exact edge comparisons, counts by stock stage,
runtime data, and immutable original receipt/report paths, blobs and SHA-256s.
There are32 provider-family records across nine distinct modules. No source or
proof file was edited for this comparison.

## Evidence and execution

Group163,256,376 JSON summaries and independent acceptance reports were read at
math-work commit8794cced2f5dfef6bf88af35163cd574b9373927. Their paths are under the
corresponding session's group/result-review/outcome directories.

Group0's raw summary is retained inside the compact accepted evidence archive at
c6fe98b6653ab982917c669b5f3b637a3b07b301. Read-only extraction directly verified:
archive201447bytes/SHA8c21ef41e4145826a73c0460354d0a67c1eea15aa4b44d91ab2ec77f10790609;
summary335970bytes/SHA1f25ad4996f7beafa826ca755851ad6e79e268e1a4e2dc7a1975abc6857c7a4b;
independent reportSHA4241ee2a6398094fc00fba3969391bc28750ea4a9e0cf16428750b7040fd1249.
Git blob identities were checked for the archive and extracted summary too.

group0-extraction-exec.json preserves the actual successful executor output,
including the verified projected summary. The original49MB proof ZIP was not
downloaded again. Existing independently accepted full-artifact reports are the
trust basis for their source/object identity records.

comparison-method.js is the exact comparison function evaluated in functions.exec.
It uses sorted JSON equality on full identity dictionaries and returns actual
edge records and stock-snapshot counts. matrix.json identifies that execution as
V8 JavaScript; it does not invent an operating-system exit code.

native-sync.json preserves a real isolated sparse Git clone/check-out and
`git pull --rebase`, exit0, at f81f6724. The subsequent commit uses fresh API
head/tree state and an expected-head nonforced update, preserving later peers.

## Fresh Q3/Q4: loader parts versus Lake hash caches

The source-clean Q3/Q4 requests at4e1349345f75f0dfa8704617e82e92633752f255 pin the
same six canonical sources and repaired Root, but build candidate sources with
direct Lean. The recorded original attempt1 runs49227056220 and49227056240 ended
in failure. No successful fresh Q3/Q4 object families were available for this
comparison. Equality of their future primary objects remains unestablished.

Official Lean source at819816b2e0a3bf405af45ae5c7af2491d8f5bee6 explains why an
absent Lake .hash cache alone must not imply a different kernel environment:

- [Lake Build/Common.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Build/Common.lean),
  writeFileHash/cacheFileHash/fetchFileHash: .hash stores a cached file hash.
- [Lake Build/Module.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Build/Module.lean),
  clearOutputHashes/cacheOutputHashes: cached hashes are separate output metadata.
- [Lean Environment.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Environment.lean),
  readModuleDataPartsOfMod: loads .olean, .olean.server and .olean.private.
  readIRPartsOfMod can additionally load .ir.sig and .ir.
- [LeanChecker.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean),
  replayFromImports: loads module data parts and replays the last part's constants.

The exact official Git blobs and inspected source ranges are in matrix.json.

Proposed narrow compatibility adapter: continue authenticating and archiving all
original files byte-for-byte; compare only the exact .olean/.olean.server/
.olean.private part names at an import edge, requiring identical presence and
full identities. Ignore only the corresponding exact .hash names for this
compatibility comparison, reject orphan hash entries, and log metadata-only
differences without rewriting the original records. Unknown suffixes and any
unexpected .ir/.ir.sig files require explicit handling and should fail closed.
The current candidate prefix is used only by direct Lean/leanchecker commands.

This evidence milestone changes no verifier. The independent gate reviewer owns
the proposed adapter and the same-run bootstrap-receipt correction. No workflow,
proof source, existing peer claim or upstream submission is modified.
