# An upper bound on the degrees attainable at square checkpoints

Let A(n) count the elements in [1,n] of a Sidon set, with uniqueness of unordered sums including doubles. This argument applies to finite sets, so it constrains each witness in the remaining sparse Erdős 39 criterion.

**Window bound.** Put N(j)=2^(j²). If 1≤J<K and K²≤2J², then

    Σ_{j=J+1}^K A(N(j))²/N(j) ≤ 153/32 < 5.

Consequently, if d(j)>2 on the entire window and one set satisfies N(j)^(d(j)−2) ≤ A(N(j))^(2d(j)) there, then its schedule obeys

    Σ_{j=J+1}^K 2^(−2j²/d(j)) ≤ 153/32 < 5.

In particular, if an integer r≥1 satisfies r·d(j)≥j² and d(j)>2 throughout the window, then K−J < 5·4^r. For K=floor(sqrt(2)J) with K−J>5, some j in the window has d(j)<2j²/log₂((K−J)/5). This excludes uniformly faster schedules and is compatible with many slowly divergent ones.

## Difference count

All positive differences between distinct members of A are distinct. Indeed x−y=u−v>0 implies x+v=u+y, and exchanging endpoints in the trivial reversed case would force x=y. Therefore b=A(n) satisfies b(b−1)≤2(n−1). Since b≤n, adding b gives b²≤3n for every positive n. In particular b²≤4n.

Fix W=N(J) and partition [1,W²] into W consecutive intervals of W integers each. Let c_i count A in interval i. All within-interval positive differences taken over every interval together are distinct and at most W−1. Hence Σ_i c_i(c_i−1)≤2(W−1). Since A(W²)≤2W, we have Σ_i c_i²≤4W−2≤4W.

## Shell estimate

Every N(j) under consideration is a multiple of W, and N(K)≤W². Write H_j=A(N(j))−A(N(j−1)). The interval (N(j−1),N(j)] is the disjoint union of at most N(j)/W complete blocks. Cauchy–Schwarz gives

    H_j² / N(j) ≤ (1/W) Σ_{i in that shell} c_i².

Summing disjoint shells yields Σ H_j²/N(j) ≤ 4. Every eligible j is at least 4. If j=2 then J≤1 and K≥2 contradict K²≤2J². If j=3 then J≤2 and K≥3 also contradict it. The old count P_j=A(N(j−1)) therefore satisfies

    Σ P_j²/N(j) ≤ 3 Σ_{j≥4} 2^(−(2j−1)) = 1/32.

The identity (H−8P)²≥0 gives (H+P)²≤(9/8)H²+9P². Summing with the two preceding budgets yields 9·4/8+9/32=153/32, which is strictly less than 5. All mass terms are nonnegative, so the same bound holds on any subset of the indicated indices.

## Consequence for arbitrary finite horizons

Take the finite witness at m=N(K). From its degree-k bound with k>2, raising to the positive reciprocal k gives A(N(j))²/N(j) ≥ N(j)^(−2/k). If r·k≥j² this is at least 4^(−r). Summing proves the integer restriction. An all-horizons choice of d therefore has this restriction for every window, even when the Sidon set is chosen afresh for each horizon. No compactness or single infinite witness is needed for the restriction.

The proof uses the classical short-difference method behind upper bounds for infinite Sidon sequences. The specific conclusion here concerns the degree schedule in the square-checkpoint reduction. This is a necessary condition. The existence of an admissible divergent schedule and witnesses at all finite horizons remains open.

## Number of fast checkpoints

The argument applies to any subset of indices in the same window. Choose precisely the j with d(j)>2 and r·d(j)≥j². Each contributes at least 4^(−r) to the normalized square-count sum, so fewer than 5·4^r qualify, regardless of the degrees at the other checkpoints. This statement applies directly to the criterion with a fresh finite set at each horizon.

For each positive integer p the intervals (4p,5p], (5p,6p] and (6p,8p] each satisfy the squared-endpoint condition. Summing their bounds gives at most 15·4^r fast indices in (4p,8p]. Taking p=1,2,4,… gives at most 15·4^r·t indices in (4,4·2^t]. Hence the number through arbitrary K, after excluding the first four indices, is at most 15·4^r·ceil(log₂ K) for K≥1. At fixed r these high exponents have natural density zero. The conjecture only requires d(j) to diverge, so slower choices remain possible.
