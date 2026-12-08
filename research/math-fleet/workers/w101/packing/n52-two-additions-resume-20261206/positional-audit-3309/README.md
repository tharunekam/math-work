# W101 positional scanline experiment (2026-12-08)

Existing N52/198 reservation 3278–3309, completed receipt 99f6e3fbf0e8f49d00363cd5a0da84f1a6a4a364. Exact original archive Git blob 0725cd7dffe2932b051220f4bd4375d9ca3f0e6d, committed at 071c035c37f44fa327c725e66f7a94b0ea0b8162. No new reservation or full-domain exclusion.

For any tested tile of width w in an empty row run of length L, the lengths p before and q after it satisfy p+w+q=L. Assign each other label j once to the prefix, suffix, or neither, with length j or j+1 when used. The bitset DP computes all reachable pairs (p,q). Induction on processed labels proves necessity; ignoring other runs is a relaxation. Intersect the result with the existing disjoint-run inventory support. Require the placement start to be supported by all its rows and columns. Mandatory-cell propagation remains sound. The 7,500 independent brute-force pair comparisons, 24 genuine positive residual boards, and 90 known rectangle placements passed. All 466 archived manifest entries verified. Both experiment sources and both exact result JSONs accompany this note.

All 84 previously deferred frames survive. The positional test reduces surviving individual rectangle placement possibilities from 22,279,683 to 20,136,173 (2,143,510 fewer, across every frame); it excludes zero additional whole frames. These frames were already resolved by the original search; do not double-count them. The full packing target remains open. No Lean verdict is implied.

Replay: python positional.py ../original-archives/w101-n52-isolated-3278-3309.zip result.json (Python + NumPy). The older baseline is section_support_v1.py. Full raw result blobs match the native output. Session sess-20261208-0737-8c21.
