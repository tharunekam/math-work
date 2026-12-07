# Order 51 partial certificate

Let D_ij=|i−j|, A_ij=f(|i−j|), f(0)=0, with f a permutation of the 50 positive distances. Put L=∑(f(d)−d)² and q=L/51². Every class recorded here satisfies log(per A/per D)>q/256 for nonidentity f. This checkpoint covers the whole continuous range q≥.054 and exactly 50 of the 70 lower even energies. Those 50 are 2 through 52 inclusive, 90, and every even energy from 96 through 140. The 20 uncovered discrete energies are 54,56,…,88 and 92,94. This remains a partial result for the order and the registered conjecture.

The numerical natural upper is 1.193232823259. Seven odd-order reflected intervals cover [.054,.126]. Three static intervals cover [.126,.180]. The separate reflected scaling ladder covers integer L≥468, which overlaps .180·51²=468.18. The universal q≥.55 comparison is used at the top of that ladder. The underlying capacity, quotient-comparison and stochastic-expansion results and their definitions are those of the W853 worker at revision cda95115, specifically research-notes/asymptotic and its finite-energy-52, finite-energy-53 and finite-energy-55-57 predecessor packages. This packet ships the actual order-specific source, pinned numerical inputs and all replay dependencies in the derivation archive.

The finite witnesses are listed in passing-shells.json. For each of the seven nontrivial graph shells, this records the number of visited nodes and remaining full profiles, the SHA-256 of the entire uncompressed canonical leaf stream with its per-cell masks, and the integer fixed-law minimum when any leaves remain. There are 752,174 terminal profiles across those seven shells. The log lower of each individual terminal profile is checked under the same normalized quota law obtained from seed 12. The normal entry regenerates rounded planes from the stored freely chosen reference profiles. The stored profiles need no optimality property. At L≤42 the graph used the 95 original planes, at 44 through 50 it also used the first 84 trained profiles, and at 52 all 98 trained profiles. The natural occupancy plane has an independent exact total-mass check. Primary numerical outputs and C++ graph and quota summaries are in primary-calculations.tar.gz.

Five direct shells use the conditioned signed Gram improvements in conditioned-gram.md. The other summaries use the scalar, local and exact raw-lattice parts of the existing comparison. At energy 90 the 62 affected variance intervals all pass the tightened exact-energy score. The whole low-energy table has positive-directed endpoints. The separate Gram audit compares each charging option against the full signed quadratic on 24,924 individual paths. No Lean claim is attached to this arithmetic packet.

## Replaying

The normal entry uses Python 3, Node.js and a C++17 compiler named g++. It extracts into a temporary work directory. A supplied --work directory retains every generated intermediate. These commands run from this directory.

    python3 replay.py
    python3 replay.py --part geometry
    python3 replay.py --part audit
    python3 replay.py --part shells --energy 2 40 52 96 110

The full normal invocation repeats the complete geometric calibration and every arithmetic/graph shell, including expensive tangent generation and the 569,439-profile shell at L52. Geometry compares regenerated range, cofactor, reflected and static outputs directly with the versioned primary receipts. Each graph replay verifies its raw stream digest and every direct comparison again. Checkpoint identification uses the individual Git blob and SHA-256 entries in index.json.
