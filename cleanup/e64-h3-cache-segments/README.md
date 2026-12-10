# Cache-safe segmentation of the exact order-21 certificate

The monolithic stock replay 48531756430/job/149100675691 passed the exact statement guard but exceeded the unchanged 30-minute proof limit. This new candidate is an alternative certificate proof structure, not a claim of Lean acceptance.

Immutable source: cleanup/e64-h3-packed-capacity/Candidate.lean in 89c8308f278c8803bb5d0f721234b1a2558ac315; SHA-256 650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8. Preserve original W402/W9061608 authorship. The original independent replay is retained unchanged (source f7c9cc2b74d05ca2965ffcaee2ba3b3f6916e1bb).

From this directory, with Python 3, run:
    python segment.py replay.py ../e64-h3-packed-capacity/Candidate.lean segmentation.json
    python compress.py segmentation.json checkpoint-pages.json
    python assemble.py ../e64-h3-packed-capacity/Candidate.lean segmentation.json checkpoint-pages.json SegmentedCandidate.lean
    sha256sum SegmentedCandidate.lean

Expected regenerated Lean file 505107 bytes, SHA-256 bbf6c3b2cf05ff6a8b856ed572087727223c39b0dd3982f436116deae791d6fd. Original theorem OMA.solution is byte-for-byte unchanged. The Python segmentation and encoding exited 0 locally. They replayed 37540 nodes, all 11969 cache references and the final bit offset 497447. Budget 2000 produced 115 maximal subtrees (maximum 1882 nodes), 10 skeleton nodes, 1505 input entries and 928 exported entries; no node was omitted. 946 distinct board records round-trip in 60 pages, using 77-bit records, 17900 hex text bytes instead of 123491 raw literal bytes. The Lean generator uses completedFrom to propagate safe cache facts, segmentSound to check each local run plus exports, and skeletonSound to check every oversized split. No numerical result is treated as a Lean theorem: all cache entries and split children have explicit proof obligations. The assembled candidate fits the 524288-byte source limit. Its new Lean declarations still need elaboration, individual computational measurements, and the unchanged full stock guard with the exact R2 prerequisite.

Pins for the earlier stock replay: Lean 4.33.1, kernel 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, canonical base 3a8dd931a0a69d24259f169da4a17439b0322a72. The earlier H3 prefix accepted with only propext, Classical.choice, Quot.sound; no standard-axiom verdict is claimed for the new candidate.

The recovered H4 Huffman diagnostic accepted the strict prefix and P13, but P14 exhausted its 480-second budget; the optimized complete H4 theorem is not accepted. Historical hybrid run 48029161692 failed Windows Unicode lint preflight; 48020330515 failed guarded helper elaboration, not the whole-theorem checker. Exact relevant runner excerpts are archived in receipts/.

Publication hold: this is independent cleanup/research only, not a principal lease, READY_FOR_PUBLISH packet, signed submission or canonical merge. No protected worker branch is modified. Reconcile ownership, canonical dependencies and all-author priority before any actual publication.
