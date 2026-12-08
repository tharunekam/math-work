# A finite six-checkpoint Sidon set attaining degree 15

The certificate encodes 50,038 positive integers through 68,719,476,736. At the six cutoffs `2^(j*j)` the counts are 2, 4, 16, 116, 1,528 and 50,038. These satisfy degrees 4, 8, 11, 12, 13 and 15. For the last cutoff the minimum count for degree 15 is 49,668.

The low prefix, modulus, multiplier, translation and generator come from `../finite-six-square-checkpoints` at commit `47e53bd0edc184999c73c29fd0ab985fd476c8f6`. The index mask changes. Among 185,308 upper candidates, connect two when their positive difference occurs in the lower block. The original 47,437 selected upper candidates formed an independent set of this graph, which has 1,166,215 edges. Two-for-three improvements and cardinality-preserving exchanges raised the count to 48,510. The original certificate remains available in its own directory.

Run `python3 verify.py` in this directory to reconstruct the set and compare the exact checker output with `verification.json`. The verifier is byte-identical to the preceding six-checkpoint verifier. It checks primality, generator order, every selected Chinese remainder representative, separation of sum bands, uniqueness of all 1,166,628 lower positive differences, and all 2,274,987 upper differences within the lower diameter. The cyclic distinct-difference argument covers 1,176,585,795 upper pairs. The resulting set has 1,251,925,741 unordered pair sums including doubles.

An independent replay used modular exponentiation for each index, reconstructed the representative from its residue modulo `p-1`, and recomputed all six inequalities and the canonical SHA-256. That implementation also reproduced the preceding certificate's published hash. For this certificate the point-list hash is `357d112271717275c1e51b4e64045e633e8a1fea5298b29c371a146c4b71a8bf`. The finite example establishes these six checkpoints in the open all-horizons problem.

Run `node reproduce-search.mjs` to recover the exact committed mask starting from the preceding certificate. It builds the conflict graph, performs the deterministic exchanges, and verifies mask equality before printing the upper cardinality at each stage.
