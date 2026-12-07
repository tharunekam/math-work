# A local parity bound for odd-rank simplices

Let F be a K_{r+1}-free r-graph on n≥r+2 vertices, with r odd. On each (r+2)-set Q form an ordinary graph by replacing each r-edge of F inside Q by its complementary pair. The graph degrees b_i count the r-edges on Q minus i. Therefore b_i≤r. Let e be its edge count and d_i=r−b_i. Handshaking gives D=Σd_i=r(r+2)−2e; D is odd and positive. If D≥r then 2e≤r(r+1). Otherwise

    Σ_i b_i(r−b_i) = rD−Σ_i d_i² ≥ D(r−D) ≥ r−D = 2e−r(r+1).

So the indicated local inequality holds in both cases. The complete ordinary-graph census gives 768 admissible graphs at r=3, of which 35 are tight; at r=5 there are 1,887,284 and 322 respectively. This exhausts all labelled graphs of the specified orders and maximum degrees.

Let E=|F| and S=Σ_{|U|=r+1} b_U(r−b_U), with b_U the number of r-edges in U. Summing over Q yields

    (n−r−1) S ≥ (n−r)(n−r−1)E − r(r+1) C(n,r+2).

Combine this with the exact simplex boundary moment and its two integer residues from the parent directory. At r=3 it gives the exact upper bound 14 on six vertices and the upper bound 80 on ten vertices. The previously verified exact ten-vertex maximum is 75. The new finite table covers odd r=3,5,7 at n=r+2 through r+12.

Writing p=E/C(n,r), the limiting second-moment identity is r(r+1)p²+r(r+1)v+B=(r−1)(r+1)p, where v is a subsequential limit of the normalized codimension-one extension-degree variance and B is the limit of S/C(n,r+1). Both are bounded. The summed local inequality implies (r+2)B≥(r+1)((r+2)p−r). Eliminating v≥0 gives

    r(r+2)p² ≤ (r+2)(r−2)p + r,
    p ≤ ((r−2)+sqrt((r−2)²+4r²/(r+2)))/(2r).

Substitution of the de Caen endpoint p=(r−1)/r exceeds the polynomial ceiling by (r−2)/r, so this refines that general endpoint for every odd rank at least three. This argument specializes to the simplex k=r+1. Stronger odd-rank bounds are known; see Lu and Zhao, *An Exact Result for Hypergraphs and Upper Bounds for the Turán Density of K^r_{r+1}*, SIAM Journal on Discrete Mathematics 23 (2009), introduction and equation (3), https://math.gsu.edu/yzhao6/turan_den.pdf. This result does not determine the density.

The Lean candidate checks parity, the local deficit estimate and the limiting polynomial implication. The graph-to-hypergraph averaging and limit statements above are mathematical derivations pending their complete Lean bridge. Run node verify.cjs for the independent local graph census and finite tables.

## Formal finite bridge

OddSimplexFaces identifies graph degrees with actual r-edge counts on Q minus i. It proves the local handshaking identity and the per-(r+2)-subset parity inequality. OddSimplexAverage reuses CliqueFaces and SubsetSampling to sum over all subsets. SimplexBoundaryMoment matches successful codimension-one deletions to actual r-edges of an (r+1)-set, uses the flag bijection and the established opposite-count inequality, and combines the moment and sampled parity estimates in finite_odd_bound. These source-level statements are on Finset.ContainsCompleteHypergraph, the exact upstream predicate; authenticated compiler status is recorded separately.
