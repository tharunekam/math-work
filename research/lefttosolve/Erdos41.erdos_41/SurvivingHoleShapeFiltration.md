# Surviving-hole shape filtration and exact death ranks

Written partial result, not a kernel certificate. Uses exact integer zero-carry holes in the old four-term difference set; no unrestricted root implication.

Let A be integer B3 (repetitions allowed); P nonempty finite subset. Write D(X) for positive differences, 2P for unordered pair sums, K_P=D(2P), J_P=D(P).

**Exact gap identity:** D(A) intersect K_P=D(P). If x-y=p1+p2-p3-p4, x>y, compare x+p3+p4=y+p1+p2 by B3. Both x and y must be in P. Converse by padding. For distinct pair multisets U,V of A, their signed difference belongs to (P-P) excluding zero iff cancelling common entries leaves exactly one singleton on each side, both old. This follows by comparing U+{q}=V+{p} as triple multisets when sum U-sum V=p-q. B2 follows by padding.

For H>=1, k>=2 let C_k(P,H) be the catalogue of k-element B3 shapes Q in [0,H] with min Q=0, D(Q) disjoint from K_P, and D(2Q) disjoint from J_P. Both tests are translation invariant. For actual k-subsets X of A of diameter <=H,

    X-min X in C_k(P,H) iff |X intersect P|<=1.

This follows from the two exact identities; two old vertices kill the shape via their gap. Dropping the pair-sum test preserves the equivalence for actual X, giving a weaker catalogue. Distinct k-subsets of A have distinct normalized shapes: their first positive gaps determine the endpoints by B2, then the minima and shapes determine every vertex. These are necessary balanced-count tests, not sufficient for arbitrary translation/grafting.

## Exact rank budgets

Let P_s={a_1,...,a_s} in an actual increasing B3 extension to n terms of span <=H. Monotonicity and the shape injection imply

    |C_k(P_s,H)| >= choose(n-s,k)+s choose(n-s,k-1);
    |C_k(P_s,H) \ C_k(P_t,H)| >= sum_(j=s+1)^t (j-1) choose(n-j,k-2),  s<t<=n.

Use choose(u,v)=0 when v>u. First count k-subsets using zero or one old vertex. For the second count those whose second smallest rank is j, with j-1 choices of first vertex and choose(n-j,k-2) choices of remaining vertices. Each actual shape dies at exactly its second smallest rank. In particular the catalogue decrement on adding a_j is at least (j-1) choose(n-j,k-2). For a fixed cubic budget D take H=floor(D n^3); both catalogues depend only on known old prefixes. Failure rules out a continuation to n without enumerating future rows. No efficiency claim: direct enumeration can cost O(H^(k-1)). For disjoint later blocks F_i of diameter <=H, sum_i choose(|F_i|,k)<=|C_k(P,H)|, globally across scales.

## Links at each consumed gap

Write L(P,H)=[1,H] excluding K_P. Each new old gap d=a_j-a_i (i<j) is newly killed at j. If there is an extension to n within span H, F={a_l-a_j:j<l<=n} is B3 of size n-j and for every i<j,

    F subset L(P_j,H) intersect (L(P_j,H)-d);
    D(F) subset L(P_j,H).

All these gaps have an upper endpoint later than j, so the exact gap identity proves the assertion. For each consumed d there are at least choose(n-j,k-2) distinct old-catalogue k-shapes with first gap d and every other gap surviving. The same F has to belong to every such link simultaneously. The common link condition for a prospective x>a_j with x-min(P_j)<=H is exactly x outside 3P_j-2P_j: x-a belongs to L for every a in P_j iff x not in P_j+(2P_j-2P_j). In addition F must form a B3 clique in the surviving-gap graph and obey the pair-sum test. Thus in near-saturation arguments, an O(p)-size exceptional candidate set can be eliminated if its surviving-gap graph has o(p^2) edges (or B3 clique number o(p)); mere cardinality O(p) is inconclusive.

## Critical-sized hole sets must contain highly nonrandom complete patterns

With p old and p further entries at budget D, set H=floor(8D p^3). For each fixed k, the catalogue has at least choose(p,k)+p choose(p,k-1)=Omega_k(p^k) shapes. Let E=|L|, r=k(k-1)/2; even the gap-only catalogue requires r distinct positive gaps for every shape, by B2.

For comparison sample a uniformly random E-subset of [1,H]. Each fixed B3 shape survives with probability (E)_r/(H)_r (zero if E<r), so the expected gap-only shape count is at most choose(H,k-1)(E)_r/(H)_r <= choose(H,k-1)(E/H)^r. Here (x)_r is a falling factorial. At H comparable to p^3 and E=O(p^2), this is O_k(p^(3(k-1)-r)). At k=4 it is O(p^3) rather than the required Omega(p^4), giving Markov probability O(1/p). At k=7 expectation O(p^(-3)), so typically no such shape exists. Deterministically, true holes of critical quadratic size must have shape count a factor Omega(p^(r-2k+3)) above this uniform-model bound (when the denominator is positive). If the actual count is at most a fixed multiple of that bound, E must be Omega(p^(3-(2k-3)/r)), e.g. p^(13/6) for k=4.

No randomness assumption on actual holes is justified. D(F) of a finite B3 F of p vertices itself has choose(p,2) gaps and supports choose(p,k) shapes; thus cardinality alone cannot rule out the required structure. The remaining exact root is to force a deficit in the actual nested four-term-difference complements at some scale, or construct a compatible infinite sequence. Neither is proved. This is a written theorem only; full historical novelty not certified.