# Squarefree rank-three tails on a common density subsequence

Assume the bounded-rank, period-one branch, with eventual maximum exactly 3. Let A(x) denote the number of coins at most x. Let A₂ denote the set of totals representable with at most two coins. It has zero upper Banach density by the existing periodic-profile theorem. Assume every positive difference of coins occurs at most C times (C=2 suffices here).

**A counting subsequence.** There exist X_j→∞ with A(X_j)²=o(X_j). Here is the standard elementary argument. Pair counting first yields A(X)≤K√X for some K. If A(X)≥ε√X for every sufficiently large X, choose an integer R with K/√R≤ε/2. Every large disjoint geometric block (x/R,x] contains at least ε√x/2 coins. Fix a large D. For D≤x≤ε²D²/64, divide this block into J≤2x/D intervals of length at most D. The mean number of coins per interval is at least 2, so Cauchy–Schwarz gives at least (ε√x/2)²/(4J)≥ε²D/32 pairs in common intervals. There are order log D such disjoint geometric blocks in the specified range. All counted pairs have positive differences in [1,D], which allows only CD pairs in total. This contradiction proves liminf A(X)/√X=0.

**Density-one normal forms along X_j.** Fix a finite cutoff M. For a total of rank three with a coin ≤M, removing that coin puts the residual in A₂. The union over s≤M in S of s+A₂ has upper Banach density zero. The finitely many totals with rank larger than three, and A₂ itself, are negligible. Among remaining totals n≤X_j, those with a repeated coin have the form 2a+b; there are at most A(X_j)²=o(X_j) distinct such totals. Hence all but o(X_j) positive integers up to X_j have three distinct coins, each >M, in their unique optimum. The same holds simultaneously for every fixed finite set of translates: for a bounded positive translate t, A(X_j+t)≤A(X_j)+t, and moving any endpoint by a fixed amount affects only O_t(1) counts.

**Signed representation of each fixed integer.** For any fixed d and M, choose n so n,n+d have the above property. Subtract their optima and cancel any common terms. This writes d as the difference of two sums over disjoint finite subsets of S∩(M,∞), with both sides of the same cardinality at most three. Before cancellation there were three different coins on each side. By taking progressively larger M one obtains arbitrarily many such witnesses with disjoint supports, for each fixed d≠0.

**Quantitative good partners.** Let u be a signed offset, negative or with f(u)≥2. Define T(u)={s∈S:s+u≥0 and f(s+u)≤2}. The signed subset lemma implies u+sum F∈A₂ for every nonempty finite F⊆T(u). Consequently every squarefree rank-three optimum R(n) with all three coins in T(u) has n+u∈A₂. These n have upper Banach density zero. In particular (1−o(1))X_j distinct totals up to X_j possess a squarefree three-term optimum containing a coin from S∖T(u). There are at most |(S∖T(u))∩[1,X_j]| A(X_j)² such totals, by choosing the distinguished coin and the two other ones. Hence

    |(S∖T(u))∩[1,X_j]| ≥ (1−o(1)) X_j / A(X_j)².

For finite lists of fixed offsets u, the same density-one family of normal forms witnesses all these hitting conditions, possibly with a different member of each triple for each u. For f(u)=2, every sufficiently large coin outside T(u) extends the optimal pair of u to its unique optimal triple. The qualitative existence of infinitely many such extensions was previously known by squarefree augmentation. The common density subsequence, equal-cardinality signed tail witnesses for arbitrary d, and the diverging lower bound above strengthen that conclusion in the H=3 case.

This argument gives no uniform upper bound on the size of T(u). It supplies no fourth-coin optimal extension and no complete root proof.

## Uniform covering by links of all optimal pairs

Let E_X be the 3-uniform hypergraph on the denominations whose edges are the squarefree shortest triples of totals at most X. Its edges correspond bijectively with their totals. For an optimal two-coin multiset U of sum u, let L(U) be the set of coins s for which U with s adjoined is the unique optimum of u+s. This is precisely the complement of T₂(u). An edge of E_X missing L(U) has all its three distinct coins in T₂(u), so subset closure puts its total n in A₂−u. Therefore, for every X and every optimal U,

    #{E∈E_X:E∩L(U)=∅} ≤ sup_{y≥0} |A₂∩[y+1,y+X]|.

Upper Banach sparsity makes the right-hand side o(X), independent of U, even when U varies with X. Along the counting subsequence |E_(X_j)|=(1−o(1))X_j. This yields both the uniform link-covering property and the uniform quantitative lower bound on link size.

Under the strengthened positive-difference bound for differences which are themselves denominations, each coin a has at most one partner b∈S with a+b∈S. Such a pair can be a loop (2a∈S). Every remaining two-coin multiset is optimal. Thus the link-covering inequality applies to all ordinary pairs of vertices outside this matching. It does not say that choosing a fixed edge meets every link simultaneously: the exceptional edges can depend on the pair U.
