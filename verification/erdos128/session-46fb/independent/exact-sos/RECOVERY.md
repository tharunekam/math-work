# Offline recovery of the independent D2 verifier

Session: sess-20261214-0605-46fb. Recovered on 14 December 2026 UTC.

The local execution environment became unavailable before the new root-right search launched. This recovery creates GitHub blobs only. It does not alter any Git ref or manufacture missing certificates.

## Recovered executable source

- verify_d2_sos.py: SHA256 2f126b2be3d590a544f4080c63866a77f21fd2a4a42039fbc93e94005c40bb9a. Recovered bytes match the independently recorded pre-outage hash exactly.
- freeze_union.py: SHA256 fa3687501218f73a51d3056bd79fd5fc81bd79be229a6d76fe89c86698565abf. Recovered bytes also match the pre-outage hash exactly.
- test_verifier.py: restored from its complete retained patch payload; current SHA256 6f4cfa100a9d4beea8c2ed70a9556abfa8c0db99a0d53437637037331a4d39ad. Its old source hash was inside the offline receipt and was not separately retained. The restored script has not been rerun.

The original 33 test outcomes were observed passing before the outage. They used 17 fixed actual node records; those fixture payloads are currently unavailable except for the recovered root record. They must be restored or replaced by a separately recorded fresh fixture before rerunning this harness. No new test result is claimed.

## Immutable dependencies

All five pinned source dependencies were fetched and hash-checked at math-work commit a6d9daa99de5af087e54d3150554a22c61f1f648. The source_closure table in recovery.json maps each immutable original path and Git blob to its required source-snapshot destination. Reuse those exact bytes; the verifier reads and hashes these files but never imports or executes them.

The verifier itself uses only standard-library Fraction arithmetic. It reconstructs D2 independently, fixes the 14 labels, 33 edges, heavy core 0 through 7, independence bound 2/5 and sole orientation w0 >= w5, and checks every capacity dual, half, mixture, product, square, and residual matrix entry. Rooted signed-path ancestry and complete branch coverage are checked separately from individual leaf acceptance.

## Historical 404-record baseline

Before the outage the independent checker exited zero after 16.3 seconds, accepting 198 conditional q leaves: 2,296 feasible halves, 4,592 capacity duals, 15,076 facet products, 1,266 square terms and 38,808 matrix entries. There were 206 split records and 9 open frontier cells. Maximum checked leaf depth was 19. The numerical search's exit 137 was not mathematical evidence.

Previously recorded hashes:

- Baseline snapshot manifest: 916c0f6f4cb5d1606744a6ec17c5f3fc594143f293c638d5d889eec8b1b6d258.
- Exact replay receipt: a9f7bd47bd87981801d0e312b9c42ee6414c1ce8b3fdbe29dadebdce39f19d3b.
- Open-frontier export: a43aad9f785b511d973db6a801e092773d40ed4c106c142b3d142ac17ba52dfe.
- Test receipt: 6c1a00ed09fe26c342615faf42e4b2edbeac54424fb5e02ffb50f833d423d424.

These are retained observations and hash commitments. They do not substitute for the raw certificates. Of the 404 original records, only node-00001.json has been recovered. Its 967 bytes exactly match its previously observed SHA256 83681b821aeaa80afb8aca4cbb9a43d2f9c5de678af4476b8fa1437d2055fa60. The other 403 records, including all 198 closed-leaf payloads, remain offline. The full historical baseline cannot be replayed from this recovery alone.

## Intended root-right work

recovered-root/right-seed.json is explicitly synthetic. Its sole signed path is

    [[0,0,0,-1,-1,-1,-1,0,-1,0,0,-1,0,-1], "-1/2"]

under the unchanged full D2 domain and orientation. This is the right child of the exactly recovered root split. It was frontier-008 in the verified baseline, and the intended initial budget is 300 nodes.

No root-right search was launched. The live resumed cache could not be inspected after the outage, so its current absence there has not been established. Check current ownership and live-cache exclusion before launching. Parent provenance and the synthetic seed's byte hash are recorded in recovery.json.

## Completion limits and attribution

A valid partial-cache replay exits zero while explicitly reporting an open frontier. Add --require-complete for a completion gate; a valid partial cache then exits 2. Full packets require an expected SHA256. Exact rational acceptance does not prove the orientation-removal lemma, Lean acceptance, or the registered root. None of those gates is marked complete here.

The original graph and RLT framework are credited to W9061604 and collaborators at cab699ae1168696a0bef6ff3be234429737df6b2. The square-aware symmetric-matrix architecture follows session sess-20261211-2255-82f0 and its independent_square_review.py, SHA256 9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af. D2 reconstruction, source binding, ancestry/coverage checks and recovery are by session sess-20261214-0605-46fb.
