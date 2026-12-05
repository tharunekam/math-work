# Factor-label count in a Ramsey grid product

Let both seed graphs avoid every red or blue clique of order k and have order at least N. Assign each vertex of each factor one of q labels. Within rows and columns keep the seed colors. Outside rows and columns use any Boolean table of the four endpoint labels and the two seed colors. The table and the labels may be selected after both seed graphs are known.

Set r=floor(sqrt(2k))+1 and B=R(r,k)+(r−1)r. If qB≤N, the heaviest label class in each factor has size at least B. In each color, greedily removing r-point cliques gives r such disjoint cliques; after removing (r−1)r points the class still has the off-diagonal Ramsey threshold. On the chosen rectangle every endpoint has the same corresponding factor label. The previous elementary 16-table lemma combines the two packed seed families into a monochromatic square of order r²≥2k. Therefore a successful (2k,2k)-avoiding completion necessarily satisfies

    N < q [R(r,k)+(r−1)r] ≤ q [C(k+r−2,r−1)+(r−1)r].

The second comparison uses the classical Erdős–Szekeres binomial bound. Its bracket grows as exp(O(sqrt(k) log k)), uniformly subexponentially in k. Thus the label count must reach N up to a subexponential factor. For Ramsey-critical N=R(k,k)−1 it must have the same exponential rate as the seed order, including along subsequences on which that rate converges. The model permits arbitrary vertex labels on each factor. A general independent label for each of the N² grid cells has different hypotheses.

Exact integer examples use the classical finite lower bound N≥k·2^floor((k−6)/2). At k=256 the argument requires at least 53,103,859 labels, at k=1024 at least 2^253, and at k=1,000,000 at least 2^484597. Each conservative cutoff was verified by the two integer inequalities (q−1) B≤N<q B. These are restrictions on a particular class of constructions, with the true diagonal Ramsey limit unresolved.

The joint Lean gate audits the finite Pascal bound, the label-packing implication, and the limit of the explicit envelope [2(k+r)^r]^(1/k). Their specialization to successful schemes uses exactly the upstream diagonalRamsey definition embedded in the verified Support dependency. The conclusion is conditional on a successful scheme and on q recording used labels. It does not construct a scheme.

The equivalence of limits holds on every common subsequence of indices tending to infinity. Hence successful schemes must reproduce all subsequential exponential rates of the canonical diagonal Ramsey numbers, even if the latter sequence oscillates.
