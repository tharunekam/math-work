# Almost-quadratic intervals of logarithmic ordered representation

Let r_A(n) be the number of ordered pairs from A² summing to n. All logarithms below are natural.

**Theorem.** For every c>0 there are a single A⊂N₀ and increasing integer endpoints U_j<V_j<U_{j+1} such that

    sup_{U_j ≤ n ≤ V_j} |r_A(n)/log n − c| → 0,
    U_{j+1}/V_j → 2,                 log V_j / log U_j → 2.

One explicit choice of scales gives V_j∼U_j²/[4(log U_j)^5]. If G is the union of these closed integer intervals, then

    Σ_{2≤n≤N, n∉G} 1/n = log log N + O(1).

The logarithmically weighted density of G is therefore 1. Its lower natural density is 1/2 and its upper natural density is 1. Some integers outside G may also satisfy the desired approximation. This theorem identifies guaranteed intervals; it does not settle the all-integers problem.

The proof uses an interval of consecutive summands and a sparsely sampled set. It is independent of the finite-field method in the earlier branch notes.

## One stage

Suppose all membership decisions through Y have been fixed and let O be the chosen old elements. The induction will give |O|≤Y^(1/2+o(1)). Begin with an empty prefix and sufficiently large Y. Set

    W=floor(Y/log Y),             D=Y+W,
    U=2D+1,                       V=floor(W²/(log W)^3).

Insert the full integer interval P=[Y+1,D]. Above D, partition the integers into consecutive strata with prescribed cumulative mass increments of one, using the continuous density ρ(t)=c log(t)/(2W). Concretely let F(t)=∫_D^t ρ(u)du. For each nonnegative integer k keep the integer points t>D with k≤F(t)<k+1 in the same stratum. Choose one of those points uniformly and independently in each stratum up to and including the stratum containing V. Only strata through V affect the construction; complete the last stratum before choosing, then discard any selected point above V. Write B for the selected points. For large Y all relevant strata have cardinality comparable to W/log Y, since log t is comparable to log Y throughout [D,V+O(W)] and rounding endpoints costs at most two integers.

For any integer interval [u,v]⊂[D+1,V], its number of selected points differs from F(v)−F(u) by O(1), deterministically. All intervening complete strata contribute exactly one and the two boundary strata have bounded contribution. For U≤n≤V, exactly the possible sparse partners of P lie in [n−D,n−Y−1], an interval of W integers above D. Throughout this interval log t=log n+O(1) since n≥2D+1, so

    2r_{P,B}(n) = 2 |B∩[n−D,n−Y−1]| = c log n + O_c(1).

Here r_{P,B} counts the orientation with its first entry in P. All representations internal to O∪P have sum at most 2D.

## Uniform bounds for the other pairs

Let p_* be the largest point-selection probability in any relevant stratum. The cardinality bounds give p_*≤C_c log Y/W. For each fixed n, let Z_n count unordered pairs of distinct B points summing to n. Their expectations sum to at most n p_*², because points in distinct strata are chosen independently, and distinct points in the same stratum cannot both be selected. For any positive integer t,

    Pr(Z_n≥t) ≤ (n p_*²)^t/t! ≤ (e n p_*²/t)^t.

Indeed distinct unordered pairs with sum n have distinct endpoints. A collection using a stratum twice cannot all occur. Otherwise its pair events are independent, so summing their product probabilities over t-element collections gives the bound. There is at most one additional diagonal ordered representation. Uniformly for n≤V, n p_*²=O_c(1/log Y). With t=ceil(4 log Y/log log Y), a union over at most V≤Y² targets gives probability tending to zero that any Z_n≥t.

For old–sparse pairs fix n. The count |B∩(n−O)| is a sum of independent stratum-hit indicators whose total mean is at most |O|p_*=Y^(−1/2+o(1)). The same factorial bound, now with threshold six, gives probability Y^(−3+o(1)) for a fixed n. A union over ≤Y² targets shows that some realization simultaneously has at most five such partners at every n and satisfies the preceding sparse-pair bounds. Including both orientations proves r_A(n)=c log n+O_c(log Y/log log Y) uniformly for U≤n≤V, and log n≥log Y.

The same set can enforce bounded additive error on **every fixed shorter power range**. At each stage, for each integer k with 2≤k≤sqrt(log Y), impose the additional test Z_n<ceil(8k) for every n≤W^(2−1/k). On this range n p_*²≤W^(−1/k)(C_c log Y)²≤Y^(−1/(2k)) for all sufficiently large Y, uniformly in these k. The last inequality follows from k log log Y=o(log Y) uniformly up to sqrt(log Y). The factorial bound gives probability at most Y^(−4) for a single failure. The union over all k and all n costs o(1). For any fixed δ∈(0,1) choose k with 1/k<δ. Since log W/log U→1, U^(2−δ)≤W^(2−1/k) for all sufficiently late stages. Thus the resulting single A satisfies |r_A(n)−c log n|=O_{c,δ}(1) for every U_j≤n≤U_j^(2−δ), simultaneously in the sense that each fixed δ has its own bound and starting stage.

## Iteration and size of the gaps

At the end of the stage, freeze through V. There are O_c(V log Y/W+1) selected sparse points, W new interval points, and at most Y+1 old points even without the induction hypothesis. Since V∼Y²/(log Y)^5, the next frozen set has size at most V^(1/2+o(1)), as required. Later stages alter no count at n≤V. The union of the stabilized prefixes is a single A with the stated estimates. The finite positive-probability choices can also be made by finite exhaustive search when the parameters and acceptance bands are computably specified.

With Y=V_{j−1}, U_j∼2Y and V_j∼Y²/(log Y)^5. Put L=log Y. Then log V=2L−5log L+O(log L/L), so log log V−log log Y=log 2+O(log L/L). The harmonic mass of the gap is log(U/Y)+O(1/Y)=log 2+O(1/L). The sequence of successive L grows at least geometrically, so both error series converge. An initial finite interval only alters an additive constant; a last partial stage changes log log N and the harmonic sum by bounded amounts. This gives the stated O(1) remainder. At V_j the proportion of covered integers tends to 1 since U_j=o(V_j); immediately before U_{j+1} it tends to 1/2, which gives the two natural densities.

## Why the gaps matter

For n=2Y+W+1, reflection exchanges the endpoints of P and gives precisely W ordered P–P representations. This integer lies in the gap before U, and W/log n→∞ along the stages. Thus the very set constructed here has an infinite normalized limsup. More generally, suppose a set satisfies r_A(s)≤C log N through all sums of pairs from an interval I of length W situated below 2N, and through all sums of pairs of elements of A in [0,2N]. Counting ordered pairs yields |A∩I|≤sqrt((2W+1)C log N) and |A∩[0,2N]|≤sqrt((4N+1)C log N). The total number of representations of targets in [N,2N] involving an entry in I is therefore O_C(sqrt((W+1)N) log N). If W=o(N), this is o(N log N). A single short seed interval obeying the desired global upper bound cannot supply the leading term across a whole doubling interval. Another input set or a different transition is required for the root. No priority claim is made; the estimates in this note are ordinary mathematical proofs. The registered full theorem has no Lean receipt here.
