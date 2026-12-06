# A quadratic neighborhood of every balanced five-cycle blow-up

Let G be a finite simple triangle-free graph, let E(x) be the sum of x_i x_j over unordered edges, and put B(x,y)=E(x+y)−E(x)−E(y). For any probability weighting w write m(w) for the minimum E(x) subject to 0≤x≤w and ∑x=1/2. Suppose the positive support of another probability weighting c induces a complete blow-up of a five-cycle. Each of the five cyclic classes has c-mass 1/5. The vertices within each class may carry arbitrary positive masses.

**Theorem.** For d=‖w−c‖₁≤1/5,
$$
m_G(w)\le \frac1{50}-\frac3{20}\left(\frac25-B(c,w)\right)+\frac18d^2.
$$
Every vertex has c-weighted degree at most 2/5, so the parenthesized term is nonnegative. The proof gives ten explicit feasible half-weightings at w.

## The ten half-weightings

Choose two nonconsecutive full classes F in the cyclic quotient and a pivot class P adjacent to exactly one member of F. There are ten such choices. At c take all the mass of F and half the mass of P, giving a half s with E(s)=1/50. Every member of P has selected neighbor mass 1/5.

A vertex outside the five classes can see members of at most two classes. Any two classes it sees are nonconsecutive, since an edge between adjacent classes is complete and G is triangle-free. Pad its list of visible classes to two nonconsecutive positions b,e, using zero when a class is missing. For a given half s, the vector of selected class masses is ν/10, with entries two on F, one on P and zero elsewhere. Include that outside vertex in the full set S exactly when ν_b+ν_e≤2. Include every member of the full classes in S. The choice of padded positions is fixed across all ten halves.

For each choice take x=w on S, take x=0 outside S∪P, and take a common proportion of w on P to make the total 1/2. Since c(S)=2/5 and c(S∪P)=3/5, every such proportion exists: each set mass changes by at most d/2. The pivot mass w(P)≥1/5−d/2≥1/10.

## Average first variation

Put z=x−s and D_i=∑_{j~i}s_j. All pivot coefficients equal 1/5 and ∑z=0. Therefore
$$
B(s,z)=\sum_{i\in S}(w_i-c_i)\bigl(D_i-\tfrac15\bigr).
$$
A full-class vertex has average coefficient −6/100. For instance, class 0 is full in four templates, and in these the two neighboring slots have total selected numerators 0,1,1,0, in some order. Subtracting the four pivot numerators of two gives −6. An outside vertex with neighbor fractions u=5∑_{j∈C_b,j~i}c_j and v=5∑_{j∈C_e,j~i}c_j has average coefficient (3u+3v−12)/100: precisely six templates include it, and their ν_b and ν_e each sum to three. The accompanying checker verifies these integer sums for all five padded pairs. Thus each outside vertex has an additional first-order saving (3/20)(2/5−d_i(c)) relative to a full-class vertex. The common −6/100 coefficient cancels because the perturbation has sum zero. Inside the support d_i(c)=2/5 and outside c_i=0, so the mean first variation is exactly −(3/20)(2/5−B(c,w)).

## Uniform quadratic remainder

If the new pivot proportion is at most one half, z_i⁺≤(w_i−c_i)⁺ for every i. If it is at least one half, z_i⁻≤(w_i−c_i)⁻ for every i. Since the entries of z sum to zero, either estimate gives ‖z‖₁≤d.

For any nonnegative mass u of total M, let d_i(u)=∑_{j~i}u_j. Every edge ij has d_i(u)+d_j(u)≤M by triangle-freeness. Cauchy–Schwarz therefore gives
$$
(2E(u))^2\le M\sum_i u_i d_i(u)^2=M\!\sum_{ij\in E(G)}u_i u_j\bigl(d_i(u)+d_j(u)\bigr)\le M^2 E(u).
$$
Thus E(u)≤M²/4. Apply this to the positive and negative parts of z, both of mass ‖z‖₁/2. The cross term enters with a minus sign, giving E(z)≤d²/8. Averaging E(x)=E(s)+B(s,z)+E(z) proves the theorem. All estimates permit equality at the radius boundary.

## Original-graph consequences

In each class choose one random original vertex with probabilities 5c_i. The five choices form an induced cycle T. For every v, E[deg_T(v)]=5d_v(c). Consequently
$$
5\left(\tfrac25-B(c,w)\right)=\mathbb{E}\left[\sum_v w_v(2-\deg_T(v))\right].
$$
If the minimum vertex weight on the ambient graph is δ and every induced five-cycle has total missing incidence ∑_v(2−deg_T(v))≥k, the theorem gives m(w)≤1/50−3kδ/100+d²/8. The minimum k is 3 in the original 13-vertex graph, 2 on mask 2037, and 3 on mask 2041. In each case take the distance ρ to the union of all balanced products in that graph. This union is compact, with zero coordinates interpreted by their positive support. For ρ≤1/5 the upper bound is strictly below 1/50 whenever ρ²<6kδ/25. The original and mask 2041 thresholds are 18δ/25, and the mask 2037 threshold is 12δ/25.

In particular, given such a c and an arbitrary positive probability weighting y, let w=(1−ε)c+εy. With D=‖y−c‖₁ and A=(3/20)(2/5−B(c,y)), the upper bound is 1/50−εA+ε²D²/8. For the three original graphs above, A>0, so every such ray becomes strictly sparse for sufficiently small ε>0.

For a simplex with one corner c, checking d_i≤1/5 and d_i²≤8A_i at every other vertex suffices for the entire simplex, where d_i=‖v_i−c‖₁ and A_i=(3/20)(2/5−B(c,v_i)). This follows from convexity of the squared norm and affinity of A. If the inequality at a vertex is strict, any convex combination giving it positive coefficient is strictly sparse. These criteria require no assertion that all weights in a larger neighborhood have the same optimum selector.

## Optimizing which outside vertices to fill

For each template, fill an outside vertex v whenever its actual selected-neighbor mass d_v(s) is at most 1/5. This includes the previous padded choices, and the possible extra choices have nonpositive first variation. Define

$
g_v(c)=\frac1{10}\sum_{k=1}^{10}\max(0,1/5-d_v(s_k))-\frac3{50}.
$

For a vertex in the five classes this formula gives zero, as its adjacent classes carry the full complete-product neighborhoods. For an outside vertex the resulting mean first-order saving is exactly g_v(c), and the padded rule proves it is nonnegative. The feasibility and remainder arguments are unchanged. Consequently

$
m(w)\le\frac1{50}-\sum_v w_v g_v(c)+\frac18\lVert w-c\rVert_1^2.
$

The companion `verify_balanced_tangent_gains.mjs` computes the exact minimum of ∑g_v over every balanced capacity in each of the three original graphs. Within a fixed maximal product represent 5c on each class by nonnegative coordinates of sum one, eliminating one coordinate per class. There are at most three free coordinates. Each d_v(s_k) is affine. The sum of the positive parts is affine on each polytope cut by its sign hyperplanes. Its minimum on every such polytope is attained at a vertex. The checker enumerates every linearly independent intersection of the requisite number of distinct hyperplanes, including all class facets. It retains feasible points, evaluates every original term, and compares exact integer ratios. Every smaller product is contained in one of the maximal products. The zero coordinates at a product boundary give the same physical gain as computing it on the smaller positive support.

| Ambient original mask | Maximal products | Feasible arrangement vertices, counted by product | Minimum ∑g_v | Guaranteed strict if |
| --- | ---: | ---: | ---: | --- |
| 8191, the full graph | 42 | 930 | 8/75 | ρ≤1/5 and ρ²<64δ/75 |
| 2037 | 6 | 32 | 2/25 | ρ≤1/5 and ρ²<16δ/25 |
| 2041 | 6 | 14 | 3/25 | ρ≤1/5 and ρ²<24δ/25 |

Here δ is the minimum w-coordinate of the ambient graph. The exact per-product records include the facet and hyperplane counts and an attaining rational capacity for each minimum. The constants bound these ten first variations. The theorem gives upper bounds on the true optimum and makes no converse claim about the boundary of the displayed neighborhoods.

The nearest product capacity and the linear deficit can also be found without an optimization routine. For fixed cyclic classes the exact L₁ distance is w(outside)+∑|w(C_j)−1/5|. Among nearest capacities, minimize B(c,w) by retaining the least w-degree vertices up to mass 1/5 in each heavy class. In a light class retain all w and place the missing mass on a vertex of minimum w-degree in the class. This optimizes the earlier bilinear-deficit bound among nearest points of that product.

## Reproduction

Run `node verify_balanced_blowup_tangents.mjs` from this directory. The program authenticates the original Lean adjacency and the registered cyclic-fibre table, derives every induced five-cycle and every required coefficient, and checks two exact nonuniform rational perturbations of each of the 324 registered supports. At each perturbation it checks all ten original physical halves, their box and mass constraints, and the claimed estimates. The 6,480 numerical profiles supplement the general proof above. The JSON records every original missing-incidence census and the input digests.
