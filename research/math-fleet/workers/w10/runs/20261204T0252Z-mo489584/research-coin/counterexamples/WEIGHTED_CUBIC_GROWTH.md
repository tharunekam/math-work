# A hypothetical period-one, eventual-rank-three basis has cubic-root growth

Let A(X)=|S∩[1,X]|. Under the MO489584 hypotheses, in the period-one branch with eventual maximum rank three, one has

    c X^(1/3) ≤ A(X) ≤ C X^(1/3)     for all sufficiently large X.

This is a paper theorem. It uses the separately proved exclusion of squarefree monochromatic primitive repairs. The latter depends on the four-complete-pairs obstruction and the single-mate theorem. This estimate does not preclude a thin basis of order three.

Write f for minimum length, and A₂ for its sublevel set of rank at most two. The earlier period-one theorem gives upper Banach density zero for A₂. Positive coin differences have multiplicity at most two, and a difference that is itself a denomination has multiplicity at most one. Thus each coin x has at most one mate y with x+y∈S, including y=x. Its mate class is indexed by the sum x+y. A matched coin belongs to precisely one such class.

## Terms of lower order

All error estimates here count input multisets by their total n≤X, so every member of either input or output is ≤X. Set M=A(X). Except for the matching, each unordered pair is an optimal representation and has its own value in A₂. Thus M²=o(X); the uniform interval version is proved in LINK_TRANSPORT.md. The following exceptional triples contribute O(M²)=o(X).

1. Repetitions, or a triple containing a pair whose sum is a denomination. For the latter there are O(M) matched pairs and at most M choices of a third constituent.
2. Triples shortening directly to a coin. After the preceding deletion every pair in each remaining triple is optimal. For a fixed target coin n, two distinct such triples cannot share a denomination: cancelling one occurrence would give different optimal pairs of the same total. Hence at most M such triples per coin n.
3. A triple shortened to a pair sharing a constituent with it. Cancellation leaves a pair which is itself a coin, already counted. Also remove triples shortened to a repeated pair. For each of the at most M possible such pair totals, remaining triples are disjoint in support for the same reason as in step 2.
4. An input denomination a mated to an output denomination u in a primitive triple-to-pair equality. In a+b+c=u+v with all five labels distinct, choose a and b in at most M² ordered ways. Its mate u is determined; v−c=a+b−u is nonzero, since v≠c. Each such difference allows at most two possibilities for (c,v). The number of choices for distinguished roles is an absolute constant.

Thus the collisions still to count are a+b+c=u+v, where the input is an unordered triple of distinct coins, the output is its unique optimal unordered pair of distinct coins, all five labels differ and no input is mated to an output. In each of the input triple and the output pair no two constituents are mates. The separate monochromatic-exclusion result shows that these five labels cannot all lie in one mate class. In applying that result, E={a,b,c,W−u,W−v} has five distinct elements and contains no two different complementary endpoints with sum W. A possible fixed point W/2 leaves four complete two-element mate pairs. The center W itself need not have size bounded by X in this reduction.

## Weighted incidence estimate

Set F(t)=∑_{s∈S}exp(−ts), t>0. Let R(t) be the sum of exp(−tn) over the remaining primitive collisions above. For each collision use the 12 ways of choosing and ordering two input coins a,b and choosing one output coin u. Its remaining labels are c and v. Assign the incidence the cost

    exp(−t(a+b)−(2t/3)u) times discount,

with discount 1/2 if c and v belong to the same mate class and 1 otherwise. A fixed ordered input (a,b,u) receives at most its displayed exponential weight in total. Indeed v−c=a+b−u fixes a nonzero difference; if there are two possibilities (c,v),(c′,v′), then v+c′=v′+c has two genuinely distinct two-coin payments. Global uniqueness forces their common sum to be a coin. Both pairs therefore satisfy the same-class condition and are discounted by 1/2. This uses no bound on how many pairs can sum to one fixed coin.

For a given collision let m count same-class incidences among the six edges of the bipartite graph with three input and two output vertices. Matched classes partition their vertices; unmatched vertices contribute no marked edges. Because the five labels are not all in one class, m≤4: two outputs in one class meet at most two inputs unless all five are there, and split output classes meet at most three inputs altogether. Each marked edge is counted twice among the 12 orderings. The geometric mean of the 12 discounts is 2^(−m/6)≥2^(−2/3). The mean of a+b is 2n/3 and that of u is n/2, so the geometric mean of the 12 exponential weights is exp(−tn). The arithmetic-geometric mean inequality now gives

    12·2^(−2/3) R(t) ≤ F(t)² F(2t/3).

All sums are nonnegative, so finite cutoffs followed by monotone convergence justify the counting.

## Growth recurrence

The total weight of the unordered distinct triples is (F(t)^3−3F(t)F(2t)+2F(3t))/6. Each triple either is the unique shortest payment of its total, shortens to fewer coins, or is among the exceptions already counted. There is at most one normal triple per integer, so their total weight is at most ∑_{n≥1}exp(−tn)=O(1/t). The cumulative o(X) exceptional estimate gives o(1/t) weighted exceptions by partial summation (an O(X) bound would suffice). Since F(2t)≤F(t), these inequalities imply for small t

    F(t)^3 ≤ 2^(−1/3) F(t)² F(2t/3) + O(1/t) + O(F(t)²).

Choose r strictly between √(3/2) and 2^(1/3). For some sufficiently large K and sufficiently small t, if F(t)≥K t^(−1/3) then the recurrence gives F(2t/3)≥r F(t). As r>(3/2)^(1/3), the threshold hypothesis persists after replacing t by 2t/3. Iteration would give F((2/3)^j t)≥r^j F(t), contradicting F(s)=O(s^(−1/2)), which follows by partial summation from the elementary bounded-difference estimate A(X)=O(√X). Consequently F(t)=O(t^(−1/3)), and A(X)≤eF(1/X)=O(X^(1/3)). Finally, every sufficiently large positive integer is a sum of at most three positive coins, so the number of such multisets below X is at least X−O(1), giving A(X)≫X^(1/3).
