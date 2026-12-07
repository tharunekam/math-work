# A zero-sum game on radii, exactly equivalent to the unrestricted density question

Fix c>0, an initial scale j₀, and a sufficiently large integer R depending on c. Write H_j=R^j. For a finite ordinary B₃ parent A and j₀≤j≤J, let P_j be the integer centres y with at least c H_j^(1/3) members of A in [y−H_j,y+H_j]. Define

    g(A,J) = min_w max_y ∑_{j:y∈P_j} w_j,

where w is any probability distribution on the tested radii. If some P_j is empty the game value is zero. All nonempty P_j are finite. The unrestricted Erdős 41 assertion is equivalent to

    for every c,j₀ (and sufficiently large fixed R),  sup_A g(A,J) → 0.

The supremum is over all finite true B₃ parents, independent of their location, size and diameter. No compatible sequence of parents is stipulated. Consequently a proof may allow the adverse distribution w to depend on the entire finite parent. The adverse side needs to show that one choice of radius weights defeats every centre in that parent simultaneously.

A quantitative estimate relates this game directly to the finite cubic-rank problem. Let D_N denote the least possible maximum b_i/i³, 1≤i≤N, for an increasing nonnegative integer B₃ row. There exist C,a>0 depending on c,R,j₀ such that for all sufficiently large J,

    g(A,J) ≤ C / sqrt(D_floor(a H_J^(1/3))).

The constants do not depend on A. A probability certificate in the opposite direction gives a genuine finite cubic prefix. The same relation holds with a fixed integer enlargement of all radii after accounting for the change in c. This statement combines the geometry of the dense-centre sets with the quadratic finite encoding of QuantitativeMovingCentreCovers.md. It does not yet supply a decay rate or a proof of decay for the unrestricted game.

## Packing and rounding probability measures on the line

Take a scale H with P nonempty and m=ceil(c H^(1/3))≥2. Greedily select from P a maximal family of centres at mutual distances strictly greater than 2H. The intervals of radius H around these centres are disjoint. Each contains m distinct sites and contributes binom(m,2) different positive native gaps, all ≤2H and all different across selected intervals. Native gaps have unique ordered endpoints in a B₃ set.

For clarity, take just one of those m-site windows Q. For each positive native gap δ=u−v≤2H and a∈Q, with a≠v, consider a+u−v. Equality of two such outputs recovers v and the unordered pair of positive sites by genuine three-term uniqueness. There are at most two choices of which positive site is u. The outputs occupy at most 4H+1 integers, so

    (m−1)|ΔA∩[1,2H]| ≤ 2(4H+1).

Dividing by binom(m,2) bounds the number of selected centres by d=O_c(1). For the finitely many small initial radii where m<2, it suffices to drop these radii from the game when proving the upper bound: restricting the minimizing weights to later radii only increases the value. The later radii still give the full finite rank estimate after constants are adjusted. Thus the proof uses just radii with m≥2. At each such radius let U_j be the union of the intervals of radius 2H_j around the selected centres. Maximality gives P_j⊂U_j. Every centre in U_j serves the same mass at radius 3H_j.

For the nonzero game the finite minimax theorem gives a probability measure μ on the centres with μ(P_j)≥g for every tested j; indeed its dual objective is max_μ min_j μ(P_j). Discard centres outside the union of P_j when maximizing. Since U_j is a union of at most d intervals, one of them has μ-mass at least g/d. There is a single set of at most ceil(2d/g) integer points meeting every interval with that much μ-mass. For example take the generalized inverse distribution at levels l/N, 1≤l≤N, with N=ceil(2d/g). An interval of mass at least g/d has an interval of distribution-function levels of length ≥2/N, so a grid quantile lies inside even in the presence of atoms.

The resulting points cover the entire list at radius factor 3, each single serving point giving at least c H_j^(1/3) sites for that radius. Apply the finite quadratic centre-cover theorem, with c adjusted by 3^(−1/3). The selected blocks and ranks have the same geometric scale up to that fixed factor. This yields D_floor(aH_J^(1/3))≤C(1+d/g)²≤C'/g², as claimed. It is the one-dimensional interval rounding that prevents a factor depending on the length J of the list.

## Both implications for the original

The finite optima D_N are nondecreasing. They tend to infinity precisely when there is no infinite increasing B₃ row with b_n≤D n³ for a fixed D. Indeed bounded optima give bounded choices for every rank and a diagonal subsequence gives a single infinite true row. In the other direction all prefixes of such a row are admissible. Bounded cubic price and a positive normalized lower counting density are equivalent by monotonicity of ranks and counts. This is the established finite-prefix equivalence in the worker's kernel-checked work.

If the original holds, the quantitative estimate forces the asserted uniform game decay over all finite parents. If the original fails take its counterexample and c>0 slightly below its eventual lower density constant. At each horizon truncate it after H_J; the centre zero lies in every P_j once j₀ is large enough. Every distribution of scale weights then has a centre collecting mass one. This proves the reverse implication.

An actual test has two finite certificates. A list of nonnegative rational weights on the radii with total one gives an upper bound by scanning the finitely many centre-incidence changes. A list of centre weights gives a lower bound by the smallest covered mass of a radius. The regression computes both optimizations separately by exact rational basic solutions, compares their values and checks quantile covers after radius enlargement. No simulated finite rate is used in the infinite implication.

A planted ordinary 20-site B₃ parent attains the genuinely fractional value 2/3 at geometric radii 10^6, 8·10^6, 64·10^6 with the single density constant c=1/50. Its maximal centre incidences are exactly the three two-element subsets of the three radii. Neither player benefits from putting all its mass on one choice. The regression additionally checks 361 small genuine-parent games and four abstract test matrices, with separate exact primal and dual optima.
