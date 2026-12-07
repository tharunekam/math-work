# Target-pruning kernel calibration

The complete independent replay traversed 169648 certificate nodes and performed 106326741 recursive path calls across 518813 pruning invocations. The largest individual operation used 2363 recursive calls.

The original Lean definitions use the same ordered 3,7,15 traversals and stop each neighbor sweep when its target mask becomes empty. Four recorded inputs were independently replayed with the exact packed 22-bit row representation and a literal finite-neighbor loop. Every output and recursive-call count matched.

The eight ground Lean modules compare the existing row computation with a finite table of identical neighbor lists on these four inputs. PruningRows proves the generic equality of those functions. The actual kernel outcomes and measured compilation times are pending. The full registered candidate has its separate stock checker at run 47764559593.

Skipping the length 15 traversal at graph orders below 16 would remove only 298199 recursive calls (0.280 percent of the complete replay). The present calibration concentrates on neighbor-list evaluation across every traversal.

The same hosted diagnostic recovers the original geometry 3 archive from run 47718241005, verifies its complete ZIP digest and CRCs, checks all eight emitted verdict hashes, and extracts the three accepted source files against their original Git blobs and SHA-256 digests. Its original checked sources remain prerequisites for publisher enrollment.
