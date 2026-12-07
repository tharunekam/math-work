# Physical marked-pair transfer and the order-eleven spectrum

For a tetrahedron-free triple family on n labelled vertices, let c be the number of its ordinary triples meeting both distinguished vertices. Taking the three disjoint deletion sets (the two roots, the c completions of the pair, and the n−2−c remaining vertices) proves

    (n−3)E ≤ 2 ex(n−1,K4³) + c U(n−1,c−1) + (n−2−c) U(n−1,c).

MarkedDeletionSum proves this over actual labelled Finset families. MarkedExtremalEnvelope takes suprema in the definition Hypergraph.extremalNumber, including the empty feasible-set case, and proves an exact deletion identity for any rank and any marked face. CodegreeSpectrumEleven uses n=11 and the known unconditional `FleetHelpers.extremal_eleven_upper` at source d545cd5f4246690a6b892fb95381d62b58c6b106. The previous prescribed ten-point curve gives every upper bound. The table of ten labelled witnesses gives every lower bound. The result at c=0,..,9 is 99,100,101,102,102,102,102,102,101,99. Codegrees c≥10 are infeasible and give zero in the extremal-number definition.

The independent JavaScript replay checks all 2,732 E101 and 40 E102 words (lexicographic triples), all 914,760 four-sets, all 152,460 pair-codegree measurements, plus each of the ten explicit witnesses on 330 further four-sets. The complete source words are immutable Git blobs f57a2524151bf986e1128d630445cd1dad71350a and ce8f4bb91429a9d26a28045b9371372133519ff8 in W67. This scan verifies the high-density inputs and the explicit constructions. The structural upper bound uses the recurrence, independently of the ordinary word census. Run `node eleven/replay.js E101.txt E102.txt eleven/witnesses.json` with Node.js.

The native replay completed in the V8 environment. The new Lean source is staged for the pinned repository toolchain; source identifiers are hashes of the precise UTF-8 bytes.
