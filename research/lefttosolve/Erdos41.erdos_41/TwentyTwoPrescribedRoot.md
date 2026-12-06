# Rank 22 upper bound and strict suffix replay

The unrestricted 22-entry cubic price is at most 4765/4096, attained at rank 16 of the row

[0,6,14,23,47,68,120,252,324,540,725,1340,1757,2564,3141,4765,5560,6591,7529,8427,10476,11314].

Direct enumeration of all ordered-by-index triples with repetitions returns 2,024 distinct sums. Among triples i≤j≤k this is the full cardinality 22·23·24/6. All cubic price comparisons use exact integer cross products.

For the prescribed first 13 entries [0,6,14,23,47,68,120,252,324,540,725,1340,1757], the price is exactly 4765/4096. The strict rational cap admits 42,083 nodes across ranks 13 through 22. Their exact level counts are [1,70,1510,9205,17234,11750,2224,89,0,0]. There are zero 22-entry completions at a smaller price. The unrestricted lower bound is a different problem. Run node verify_twenty_two_root.mjs to check the witness and to replay the complete strict suffix tree from that prescribed prefix.

The work branch contains a zero-hole Lean text using the shared descending bitmask certificate. The native checks above completed; an independent pinned Lean kernel receipt for this new concrete row is pending.

A second prescribed family, with twelve-entry prefix [0,6,14,23,47,68,120,252,324,540,725,1651], has exact rank-22 optimum 3607/3087. Its independently replayed strict frontier contains 205,714 nodes at level counts [1,79,1390,12996,52144,83172,47530,8072,328,2,0], zero terminal rows, and a separate 2,024-triple upper witness. Both certificates are in the replay and JSON.
