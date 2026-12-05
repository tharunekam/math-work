# Erdős 161(i)

The target asks for the relation on pairs of densities in [0, 1/2) giving the same asymptotic order for the least balanced-set threshold. The upstream declaration is pinned at [9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/161.lean). Its definition requires both colours to occur even at density zero.

| Uniformity | Classification or remaining question |
| --- | --- |
| 1 | All densities give order n. For any witness at the least threshold T, each monochromatic vertex class has fewer than T vertices. Thus n+2 ≤ 2T, while n+1 is always an admissible threshold. |
| 2 | All densities give order log n. A random colouring bounds the threshold from above, while a monochromatic clique of order log n gives the lower bound even at density zero. |
| 3 | Positive densities give order √log n. Whether zero belongs to that class requires deciding whether the diagonal two-colour triple Ramsey numbers satisfy log R₃(k) = O(k²). |
| ≥ 4 | Positive densities give order (log n)^(1/(t−1)). The double-exponential lower bound for the diagonal Ramsey numbers at uniformity four and stepping up separate the zero-density class. |

For k ≥ t, the zero-density threshold at n is at most k precisely when some colouring of the t-sets of [n] has no monochromatic k-set. This is equivalent to n < R_t(k). In particular, an upper bound R₃(k) ≤ exp(Ck²) forces a monochromatic set of order √log n in every colouring. Conversely, a uniform lower bound of this order for the zero-density threshold at n = R₃(k) − 1 bounds log R₃(k) by O(k²). Failure of this upper bound means that the ratios log R₃(k)/k² are unbounded. It does not require these ratios to tend to infinity.

The positive-density theorem is due to [Dhruv Mubayi, Corollary 3](https://arxiv.org/abs/2611.33108). The [existing proof of part (ii)](https://github.com/lefttosolve2/open-math-agents/blob/802b8a9d29a44bcc9e05ec49acf4a8005fa24a87/proofs/Erdos161.erdos_161.parts.ii.lean) contains the upper and lower bound arguments. Its Git blob is 8bf06b32b48724f393d5fd08409f2b779b353ebb. Part (i) additionally asks for the zero endpoint and the cases t=1,2.

TOne.lean develops the uniformity-one case. The complete catalog answer remains open. In particular, replacing the unknown t=3 membership by the threshold equivalence from the question would leave the requested classification undecided.

## Formal milestones

The singleton module proves the uniform bound and its Θ conclusion. The graph module combines a two-colour Erdős–Szekeres recurrence with the positive-density random-colouring bound already present in the pinned part (ii) proof. Endpoint and RamseyCrossing connect the official balanced-colouring threshold directly to the pinned library definition of the diagonal hypergraph Ramsey number. InverseGrowth transfers a quadratic exponential bound through this finite inverse, and UniformityLift transfers zero-density upper bounds from uniformity four to all larger uniformities. The research checker prints the axioms of the exported conclusions.

## Approaches to the missing triples case

A pair-parity construction colours a triple by the parity of its three graph-edge colours. A graph clique whose edges all have colour b induces triples all of colour b. The two-colour graph Ramsey bound therefore forces monochromatic subsets of order log n, too large for a counterexample to the square-root logarithmic lower bound.

An ordered lexicographic product with red for a repeated lower fibre and blue for a repeated higher fibre also falls short. A monochromatic set can use two or more vertices in at most one fibre. For each colour, its maximum size in the product is exactly the sum of the two factor maxima minus one: use a largest base clique and place the largest inner clique at the appropriate extreme. Iterating a fixed nontrivial base therefore gives a largest monochromatic set of logarithmic order.

The outstanding condition concerns unbounded growth with k. Checking any fixed finite list of Ramsey numbers cannot decide it. [Mubayi, discussion following Corollary 3](https://arxiv.org/html/2611.33108v1)

### Two graph-to-triple stepping-up attempts

Take the 2ⁿ binary strings ordered by their binary value. For x < y let δ(x,y) be the largest coordinate on which they differ. For x < y < z the two successive δ values are distinct. Consider colouring the triple by a graph colouring of that pair of coordinates.

* If the graph colour is used independently of the order of the two δ values, any monochromatic coordinate clique of size r produces a full monochromatic subcube of size 2ʳ. Fix all coordinates outside the clique to zero. Both δ values of every increasing triple in this subcube belong to the clique. The bound R₂(r,r) ≤ 4ʳ therefore forces a monochromatic set of at least 2^⌊log₄ n⌋ vertices, which is at least √n/2. On hosts of size 2ⁿ this construction cannot make the ratio of the largest monochromatic size to √log(host size) arbitrarily small.
* Suppose descending δ values always reverse the graph colour used on the same unordered pair of ascending δ values. Then each prescribed colour has a homogeneous set of n+1 strings. Induct on the number of available coordinates, splitting at their largest coordinate j. For the chosen colour b, put a lower coordinate i on the left when the ascending pair (i,j) has colour b, and on the right otherwise. Build the two inductive sets on their respective coordinate subsets, padding unused bits with zeros, and set bit j to 0 on the left and 1 on the right. Two left strings and one right string have ascending successive δ values with colour b. One left string and two right strings have descending values with the reversed colour b. If the input has n coordinates, the two recursive cardinalities sum to (n−1)+2. The empty coordinate set starts with its single string.

These arguments concern the specified colouring rules. Allowing two unrelated graph colours for the two orders introduces a different construction.

For two unrestricted graph tables U and D (ascending and descending δ), the search on binary strings has an exact recursion. For each colour b and allowed coordinate set A, let M_b(A) be the maximum size of a homogeneous set. If A is empty the value is 1. Otherwise let j be the largest coordinate, B = A ∖ {j}, L = {i in B | U(i,j)=b}, and R = {i in B | D(i,j)=b}. Then M_b(A) = max(M_b(B), M_b(L)+M_b(R)).

To prove the upper bound, split a candidate by bit j. If both sides occur, the first-difference coordinate of every pair on the left belongs to L, by testing against a point on the right. Projecting onto L therefore preserves all first differences and all triple colours on the left. The right-hand argument uses R. Conversely take optimal sets supported on L and R with opposite j bits. The two possible patterns for a crossing triple give colour b by the definitions of L and R. This yields equality, including the case where a side is a singleton.

Exhaustion of all pairs of tables in dimensions 1, 2, 3 and 4 gives minimal largest homogeneous sizes of 2, 3, 4 and 4 on 2, 4, 8 and 16 vertices, respectively. The script also checks the recursion against every vertex subset for dimensions through 3. These finite values do not determine the asymptotic growth.

### Random choices of the two tables

Put N = 2ⁿ. For each coordinate pair choose its two table values independently of the other pairs, with each value marginally a fair bit. The two values at the same pair may be correlated. Fix a colour b. Let W(A) be the size produced by always using the split term W(L)+W(R) in the preceding recursion, with W(∅)=1. It is the size of an actual homogeneous set.

For m=|A|, both |L| and |R| have the binomial distribution with m−1 trials and success probability 1/2. Conditional on either chosen coordinate subset, its internal tables still have their original law. The two recursive sizes need not be independent. Induction and linearity of expectation give E W(A)=m+1. For the second moment use (u+v)²≤2u²+2v². If B is binomial with these parameters, then E[B(B+1)]=(m−1)(m+2)/4. Consequently the bound E[W(A)²]≤1+3m(m+1)/2 holds by induction: its recursive upper bound is 4 E[1+3B(B+1)/2]=1+3m(m+1)/2. The base case is equality.

Paley–Zygmund now gives probability at least 1/6 of a monochromatic set of size at least (m+1)/2 in each m-coordinate subcube. Partition the n coordinates into q disjoint blocks of size ⌊n/q⌋ and ignore any remainder. The within-block tests depend on disjoint table entries, hence the probability that they all fail is at most (5/6)ᑫ. Taking q=⌈log n⌉ shows that with probability tending to one these rules have a homogeneous set of order at least n/log n. This exceeds the square-root scale required to separate the triple endpoint, since n=log₂ N. The following deterministic bound also covers exceptional tables.

### A deterministic obstruction for every pair of tables

Set p_b(A)=M_b(A)−1. These quantities are monotone under inclusion, by embedding a smaller cube as a coordinate subcube. For every finite set A of coordinates, |A| ≤ p_0(A)p_1(A). On the empty set both sides vanish. For the inductive step use the largest j in A, and for each b use its two restricted coordinate sets L_b and R_b from the recursion. Induction and monotonicity give

    |L_b| + |R_b| ≤ (p_b(L_b) + p_b(R_b)) p_(1−b)(A)
                   ≤ (p_b(A) − 1) p_(1−b)(A).

The second inequality is the lower-bound direction of the split recursion. Summing over b counts each coordinate below j twice. Both p_b(A) are at least 1 when A is nonempty, since two vertices are homogeneous in either colour. Thus 2(|A|−1) ≤ 2p_0(A)p_1(A)−p_0(A)−p_1(A) ≤ 2p_0(A)p_1(A)−2, completing the induction.

At least one colour therefore has a homogeneous set of size at least 1+⌈√n⌉ on a cube with n coordinates. Every two-table rule therefore falls short of the separation needed for triples on 2ⁿ vertices. The same product bound for a broader class of two-column colourings was established by Yi Yu. [A Quadratic Forcing Dimension for Ordered Two-Column Colourings](https://doi.org/10.5281/zenodo.24764944)

The same counting proof excludes prefix-dependent versions of the two tables. At the first split j allow the colour lookup to depend arbitrarily on the common binary prefix above j. On any coordinate subcube, with a fixed assignment to its other coordinates, this prefix is fixed when j is its largest free coordinate. For each b choose the left and right child subcubes supported on L_b and R_b, respectively, with the other lower coordinates fixed. Their colour-b homogeneous maxima add inside the parent, and each child's opposite-colour maximum is at most the parent's. The induction above applies to each child with its own fixed bits and its own tables. Summing over b again counts the lower free coordinates twice. Thus varying a table from one node to another in the coordinate tree still forces a homogeneous set of size at least 1+⌈√n⌉. This argument uses the condition that the two cross-triple tests at that node depend only on the side of the close pair and its first-difference coordinate.

### Pair labels and random edge orders

One way to introduce dependencies between triples is to label the pairs first. For vertices i < j < k, let the triple colour be any fixed function of the ordered labels on ij, ik and jk. If the labels are independent and uniform on q symbols, one can bound the chance that this construction avoids a monochromatic k-set, even if the function is chosen after the labels.

For 2 ≤ k ≤ N let X count the k-sets whose pairs all have label 1. For two independent uniform k-sets intersecting in ℓ vertices, the probability of both being counted is their individual probability squared times q raised to binom(ℓ,2). The chance of an overlap of size at least ℓ is at most (k²/N)^ℓ, by a union bound over ℓ-subsets of the first set. The terms for ℓ=0,1 contribute zero to the normalized variance. Writing r=k² q^((k−1)/2)/N, the second-moment bound gives Pr[X=0] ≤ Var(X)/(EX)² ≤ r²/(1−r) when r<1. A set counted by X is monochromatic under every rule. Along any proposed sequence with log N/k² tending to infinity and log q=O(k), the probability of avoiding a monochromatic k-set therefore tends to zero.

There is a separate obstruction to certifying such a construction by a first-moment argument over a randomly chosen rule. For fixed labels, a k-set with d distinct ordered label triples is monochromatic with probability 2^(1−d) when the values of the rule are independent fair bits (k ≥ 3). Since d ≤ binom(k,3), the expected number of monochromatic k-sets is at least that of independent random triple colours. This comparison is for the expectation. It leaves open exceptional outcomes.

For independent continuous pair labels, suppose the rule only uses their relative order in each triple. Partition the N vertices in order into k consecutive blocks of at least floor(N/k) vertices. Divide the rank distribution into M=2k−3 ordered intervals of equal probability. Assign each block pair the interval indexed by the sum of its two indices, which ranges from 3 through 2k−1. Choose one vertex per block in increasing block order. In block j, test each candidate's edges to the j−1 previously chosen vertices against their prescribed intervals. These tests use fresh independent labels. Conditional on the preceding selections the failure probability in this block is at most exp(−floor(N/k) M^(−(j−1))). The probability of any failure is at most k exp(−floor(N/k) M^(−(k−1))). On success the selected vertices have rank(ij) < rank(ik) < rank(jk) in every increasing triple, so they are monochromatic for every relative-order rule simultaneously. For k=floor(c log N/log log N) and any fixed 0<c<1, success probability tends to one. This rules out typical independent random edge orders for a separation at the square-root logarithmic scale.

For deterministic q-label assignments an elementary Ramsey estimate covers growing palettes too. Let L=q(k−1)+1. Starting with at least 1+q+⋯+q^(L−1) vertices, repeatedly choose the least remaining vertex and retain a largest class of its outgoing labels. This yields L vertices such that each vertex has a single label on all edges to later selected vertices. Assign the final vertex any label. At least k vertices get the same label, giving a monochromatic clique under every triple rule. Thus palettes with q log q = O(k) cannot separate the endpoint along a sequence with log N/k² unbounded.

The order log N/log log N for independent random edge ranks is sharp up to constants for a fixed binary rule. Colour x<y<z by whether rank(xy)<rank(xz). In a fixed k-set, monochromaticity requires the lists of outgoing ranks at its successive vertices all to be increasing, or all to be decreasing. These lists use disjoint pairs. For k ≥ 3 the two events are disjoint and their total probability is 2 divided by the product of s! over 1 ≤ s ≤ k−1. The logarithm of that product is (1/2+o(1))k² log k. A union bound over the k-sets makes the probability of a monochromatic one tend to zero when k=floor(c log N/log log N) for any fixed c>2. This bound applies to the specified rule; the earlier lower bound applies simultaneously to all relative-order rules.
