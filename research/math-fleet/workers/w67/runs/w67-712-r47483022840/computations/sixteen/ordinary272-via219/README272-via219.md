# Excluding 78 directions on 272-edge fifteen-sets with a 219-edge maximum deletion

The full roster of 34,458 fourteen-vertex 219-edge types comes from the ordinary219-generation census. A fifteen-vertex ordinary system whose largest one-point deletion has 219 surviving triples can be reconstructed by adding a minimum-degree vertex to one of these representatives. All 34,458 parent types were exhausted in 7,892,957,145 ordinary extension nodes. Their 6,796,067 labelled 272-edge children were individually tested for 78 directions, with no attainable orientation in 12,541,525 branch nodes.

This result is independent of any assumption about the number of nonfork missing triples. With the separate 220-edge-parent sweep it excludes all 9,324,333 labelled extension cases on the two largest possible parent layers. A hypothetical order-15 template with E=272 and A≥78 must have a largest fourteen-point deletion of size exactly 218, since its fifteen deletion sizes sum to 12·272.

Run `python3 verify272-high.py --via 219` to regenerate the 862 batch receipts. Each records both ordinary counters, the SHA-256 of the complete labelled child stream, the exact orientation-search count, and the digest of the empty passing stream. The supplied C source, ordinary roster, direction solver and pipeline verifier reproduce all stages from the pinned fourteen-point parent input.
