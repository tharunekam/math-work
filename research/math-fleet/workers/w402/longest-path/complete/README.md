# Longest paths and degree completion at orders 3–21

The input is the edge-minimal counterexample already derived on W402: a simple graph on at most 21 vertices, minimum degree two, at most two vertices of degree two, with those two nonadjacent, all their neighbors of degree at most three, and no adjacent vertices of degree at least four. The counterexample would have no simple cycle of length four, eight, or sixteen.

Choose a globally longest simple path and name its consecutive vertices 0 through n−1. Minimum degree two forces n ≥ 3. The proof checks each n from 3 through 21. Placed vertices outside the path use the next available labels. A degree mark in a search state asserts that the actual realized vertex has degree exactly two.

Each rotation follows a known positive chord and lists a new path on the same n vertices. Both endpoints of each such path have all their neighbors on that support. At a vertex with fewer than three placed neighbors the search tries every possible missing positive edge. The degree-two alternative requires exactly two already placed neighbors and a still-available degree mark. A fresh neighbor is represented by one new label; existence needs a single representative because the unplaced vertices are unnamed.

A marked target already has both of its neighbors. A target of current degree at least three cannot acquire a fourth neighbor if it touches a marked vertex or a vertex already of degree at least four. A 3-, 7-, or 15-edge known simple path between the pivot and target also excludes the new edge. These restrictions only exclude joins incompatible with the original graph. At an endpoint of a known longest path only targets on that path are needed. A neighbor that exists but has not yet been named is possible only while fewer than 21 vertices have been placed.

A completed subproof may be reused if its placed vertices embed injectively, with every positive edge and degree mark preserved. Its distinguished path must still be a longest path on the original distinguished support. The source search proposes embeddings by a colored graph lookup or by a different Hamilton order on this same support. The replay checks all positive edges of each actual substitution, restricts the image on the distinguished support, and rejects forward references or references to an unfinished ancestor. Equality of color signatures is not used as mathematical evidence.

## Reproduction

Run `node replay.mjs` to check all 19 archived wire blocks. Run `node replay.mjs --regenerate` to recompute every search decision and compare every byte before checking it. The search finds all admissible older targets in a single forward depth-first traversal. The wire checker independently tests the candidate neighbor as source and the pivot as target, one forbidden length at a time. It reconstructs every graph state and every branch from the wire, including fresh-label and degree-mark branches. It also validates every path that excludes a target.

The wire is one byte per pivot and one short backward reference per reused proof. Isomorphism references derive a candidate permutation from the two already available positive graphs; the decoded substitution is independently verified. Other references name an ordinal in a fixed bounded path enumeration. All compressed bytes are decoded and replayed; the optional block codec is independent of the proof semantics.

These are exhaustive finite graph certificates and executable independent checks. The generic longest-path lemmas have a separately registered original Lean checker. The finite wire and its interpretation are not yet a registered upstream Lean proof. The previously accepted upstream reductions, signed filings, and earlier full-theorem kernel runs are unchanged.
