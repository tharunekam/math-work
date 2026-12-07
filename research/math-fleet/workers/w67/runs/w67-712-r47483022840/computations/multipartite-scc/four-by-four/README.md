# Weighted four-by-four bipartite SCC certificate

Every strongly connected bipartite tournament with four distinct directional neighbourhoods on each side satisfies the following inequality for arbitrary nonnegative real vertex weights p and any real t.

    t₊³−(t−L)₊³ ≤ 3Σᵢpᵢ(t−Uᵢ)₊²+6M.

Here L is total mass, Uᵢ is the weight of the outneighbours of vertex i, and M is the weighted sum of missing ordinary faces. Each alternating directed square must contain a missing face. All four faces of an alternating square belong to the complemented orientation, so the tetrahedron-free ordinary condition provides this requirement.

Independent sampling of one representative from each twin cluster extends the statement to arbitrary finite independent twin blowups. A weighted sampled set of missing cluster faces covers every square. Its expected weighted cost is the missing transversal mass. The minimum cost of an integral cover therefore bounds that mass below. Zero-weight clusters can be sampled arbitrarily.

The classifier examines the 1,001 four-element subsets of the fourteen nonconstant column patterns. Repeated neighbourhoods reduce to the previously certified universal three-by-six family. Exactly 637 distinct-column sets are strongly connected with four distinct left patterns. Permutations of the two sides and exchange of their roles produce 20 reduced types. An independent scan of all 65,536 labelled orientation matrices finds 22,730 strongly connected matrices, including 15,288 with four distinct neighbourhoods on each side. It recovers all 20 classes and audits every square by direct degree tests.

For t≤0 the bound is immediate. Positive t scales to 1. Clipping any individual mass at 1 decreases the right side while preserving the left side whenever clipping occurs. A vertex whose outgoing mass contains a clipped weight has zero residual both before and after clipping. Thus it suffices to check the unit cube.

For L≤1, expanding the squares and using ΣpᵢUᵢ=XY≤L²/4 proves the bound, where X,Y are the two part masses. For 1≤L≤2, use (1−U)₊²≥3/4−U to obtain a variance contribution at least (3/4)L(3−L)≥3/2. Outside this range the checker proves the stronger right side ≥ 1.

Each four-dimensional cube has 16·24 signed-order simplices about its centre. Their independent products give 147,456 roots per reduced case. Interpolate each positive-part residual on the opposite-side simplex to a nonnegative affine function s. The pointwise inequality l₊²≥2sl−s² gives a polynomial of bidegree at most (2,2). Its tensor Bernstein coefficients are computed with signed integer arithmetic.

Every model has at most 12 alternating squares and every face participates in at most 3. Sum the cheapest face weights of the squares and divide by 3 for an initial cover lower bound. Feasible prices on the square constraints provide further lower bounds. If needed, an exact dynamic recurrence minimizes the integral cover cost by branching on the four faces of the first uncovered square. Each tested coefficient is valid simultaneously for every cover. A failed coefficient triggers midpoint bisection along a longest normalized edge of one simplex. Recursive partitioning proves coverage of every closed product.

The coefficient scaling is 4d_L²d_R². At depth h, the product of the two vertex denominators equals 4·2ʰ. The depth ceiling 16 keeps all intermediate integers within signed 64-bit range. Every reduced class has a separately recorded zero exit status and complete checker output.

Reproduce the classification and certificate with the following commands.

    python classify.py > types.json
    python audit_classification.py
    g++ -pipe -O3 -std=c++20 check.cpp -o check
    python run.py 6 3
    python collect.py 6

The included types.txt is the deterministic row-mask input corresponding to types.json. Its exact Git blob is checked in every record.

The component argument applies to any finite number of components of these types and the universal three-by-six types. Reverse SCC order gives 3V+6M≥q³. Combining this with the exact multipartite deficit identity and Σf≥−3q³/4 yields

    5/9−D ≥ (3/4)V+(3/2)M.

The square, three-by-three and three-by-four coefficient-two subfamilies retain their stronger missing-face coefficient. This packet consists of native integer certificates.
