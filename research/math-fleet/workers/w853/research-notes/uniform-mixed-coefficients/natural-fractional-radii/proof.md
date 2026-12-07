# Certified simultaneous rays from the integer distance profile

For each order n from 30 through 45, let d=(1,…,n−1), let v lie in the real convex hull of its permutations, and let E(v)=2 sum_j j(j−v_j). With P the zero-diagonal Toeplitz permanent and r_n the certified radius in the table below,

    log P(d+t(v−d)) − log P(d) ≥ t E(v)/(4n²)     (0≤t≤r_n).

The same radius works in every direction simultaneously, including directions with no fixed bands. E is affine in v, equals sum_j(f_j−j)² at any permutation f, and is strictly positive away from d on this convex hull. The claim is strict for v≠d and t>0.

| Order | r_n |
|---|---|
| 30 | 136/10000 |
| 31 | 131/10000 |
| 32 | 126/10000 |
| 33 | 122/10000 |
| 34 | 117/10000 |
| 35 | 113/10000 |
| 36 | 110/10000 |
| 37 | 106/10000 |
| 38 | 103/10000 |
| 39 | 100/10000 |
| 40 | 97/10000 |
| 41 | 94/10000 |
| 42 | 92/10000 |
| 43 | 89/10000 |
| 44 | 87/10000 |
| 45 | 85/10000 |

The previously archived exact natural band occupancies u_j are expected counts under the natural weighted derangement law. Its Jensen plane is J(a)=sum_j u_j log(a_j/j) and satisfies J(a)≤log(P(a)/P(d)). For each row d and assigned label e, the directed cost at t=r_n is

    C(d,e)=u_d log(1+t(e−d)/d) − t(e−d)²/(4n²).

The replay uses the existing exact lower enclosure for logarithms and rounds each cost down in units of 2^−70. For each of the 21,656 directed edges it checks C(d,e)·2^70≥potential[e]−potential[d]. The sum over any permutation cancels the potentials. This proves J at that vertex endpoint is at least the specified energy margin. Concavity of J extends it first to every convex combination of the endpoints, and then to every earlier point on each ray since J(d)=0. The permanent itself need not be concave.

Run `node verify.cjs` from this checkout. The exact inputs are arithmetic/natural-occupancy-21-36.json and arithmetic/natural-occupancy-37-54.json; arithmetic/column-block-capacity/tangent.js encloses each logarithm. The two input tables already established the occupancies, natural first derivatives and several discrete transposition comparisons. Here they certify a positive uniform finite interval along the entire real permutahedron of each order. The table gives sufficient radii, not optimal radii for the permanent. The remaining integer permutations have not been classified by this computation.
