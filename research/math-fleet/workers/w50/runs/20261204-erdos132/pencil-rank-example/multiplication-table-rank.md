# Rank dependence is necessary, even for a globally frequent radius

For c≥4 place W_i=(i/(4c),0) for 0≤i<c. For every 0≤i<j<c include the upper intersection Y_ij of the two unit circles about W_i,W_j. Writing a=i/(4c), b=j/(4c), this is ((a+b)/2,√(1−((b−a)/2)²)). Write A for these c+binom(c,2)=c(c+1)/2 sites. The midpoint and the height determine a+b and b−a respectively, so no two intersections coincide. Every upper intersection has height in (7/8,1] and horizontal coordinate in [0,1/4]. Hence any upper–upper squared distance is at most (1/4)²+(1/8)²<1. All centre–centre squared distances are also <1.

The exact remaining distances are

    |Y_ij−W_k|² = 1+(k−i)(k−j)/(16c²).

Thus Y_ij has exactly two neighbours in W at radius one, namely i and j. Every original centre has zero unit neighbours in W. The incidence excess is binom(c,2). The actual unordered multiplicity of the unit length is c(c−1), strictly greater than |A| for c≥4. Its distance graph is a one-subdivision of K_c; there are no extra unit edges.

The exact one-based descending rank of the unit length is

    K_c = 1 + #{ab : 1≤a<b≤c−1}.

Indeed a positive product (k−i)(k−j) must have two different positive absolute factors of at most c−1. Conversely every 1≤a<b≤c−1 occurs at k=0, i=a, j=b. Distinct products give distinct squared distances. In particular K_c≤1+binom(c−1,2), and the culprit radius already is among the top K for every K≥1+binom(c−1,2).

For any uniform bound Σ_y(max(0,deg_W(y)−1))≤C(K)|W| on the top K lengths, even when restricted to a palette with just one globally frequent length, this forces C(K_c)≥(c−1)/2. Choosing c maximal with 1+binom(c−1,2)≤K gives C(K) of order at least √K for all large K. This is compatible with the proved conventional O(K²) upper coefficient. No assumption on heights, genericity, or tolerance is needed for the example.

The coordinate lemma UnitLiftObstruction.centre_square and the intersection/diameter facts accompany this argument. They are source candidates until directly accepted. The JSON records an exact integer enumeration of every centre/intersection pair at thirteen sizes up to c=128. It checks the unit multiplicity and the exact multiplication-table rank without computing any square roots.

## The multiplication-table asymptotic

Ford's Corollary 3, on page 373 of *The distribution of integers with a divisor in a given interval*, gives the order of the number of distinct entries in the N×N multiplication table. It is Θ(N²/((log N)^δ(log log N)^(3/2))), where δ=1−(1+log log 2)/log 2. Our product table excludes equal factors, which removes at most N integers, and takes N=c−1. Thus K_c has precisely that order of magnitude.

The family yields, for every sufficiently large K,

    C(K) ≳ √K (log K)^(δ/2) (log log K)^(3/4).

Indeed choose c maximal with K_c≤K. Apply the upper multiplication-table estimate to K<K_(c+1), and use log(c+1)≍log K from the two-sided estimate. Each admissible C(K) must be at least (c−1)/2 by the same example. In particular no O(√K) upper coefficient can hold for a single frequent length. The number-theoretic comparison uses Ford’s published theorem; the realizations and their exact ranks use only the elementary coordinate calculation.

Kevin Ford, Annals of Mathematics 168 (2008), 367–433, Corollary 3. https://annals.math.princeton.edu/2008/168-2/p01
