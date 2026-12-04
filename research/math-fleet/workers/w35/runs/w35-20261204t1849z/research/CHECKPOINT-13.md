# Checkpoint 13 — bounded q7321 ECM expansion

Status: IN_PROGRESS. The exact target retains one sorry (q7321), and the complete q7841 helper is not yet kernel-verified. No final checker acceptance or publication claim is made.

## New, disjoint search
The reviewed v4 packet contains only q7321. It fixes 64 global lane IDs, alternating L on even IDs and M on odd IDs, with 16 curves per lane and 1024 unique planned sigmas. Lane j uses 8000000+1000*j through 8000015+1000*j. Every seed is separate from prior local/hosted work. B1=1000000, B2=1000000000, per-curve deadline360s, whole-script deadline6000s, stage2 memory128MB, job110min, at most16 simultaneous jobs. Budget exhaustion is recorded honestly; planned curves are not counted as completed. The same pinned GMP-ECM source, exact input checks, positive control, numerical factor checks, saved residues, logs, and checksum retention remain in use.

Preparation and independent review passed. Runner SHA2568f50bcc91d3d773beaf79f76ac2e02f2681f8c5b4918f1f49784c511228dade0; manifest19e3db2d0f082977007c316b5f4ea1a84fcecc78ce401dfb9f4e09c4d60b6c96; workflow2b74d7986c838eaead4a3a9d124e684a91b545b0aec3f909215b81a35d7b262b. The workflow uses read-only repository permissions and the immutable triggering commit. Remaining searches will be stopped once a sufficient verified witness is obtained.

## Completed prior searches
All128 original q7321 v3 curves now completed without a factor. The final M4–7 artifacts each passed their ZIP digest and70 internal file hashes. Their saved residues are reserved for disjoint extensions: M0–3 to runtime_setup, M4–7 to repo_audit. The L4–7 extension also completed32/32 curves, all exit0 without a factor; original artifacts remain unchanged. These bounded negative outcomes do not establish primality or global nonexistence.

## Proof verification
Canonical-cache diagnostic run47430877383 at87387c08e88e8245481786c1e6909303c27c069a produced separate V51_fast, V51_batched, S01_fast and cache receipts. Compiler outcomes are being inspected. Full BatchedV2 checking remains gated on actual batched-node and S01 acceptance.

Shared exact-target lease was renewed atomically in6bb4732e56d9f273ed74e3a288b40575873bcf70, revision1082, through2026-12-04T23:21:04Z. Root and neighboring claims were unchanged.
