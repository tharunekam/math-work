# A deterministic bound for large forbidden palettes

For every integer m≥59,005,785,927 and every integer c>m there is an exact c-edge-coloring of the countably infinite complete graph such that no infinite induced complete subgraph uses exactly m colors. We prove the near case m<c≤1500m for 59,005,785,927≤m<2⁴² below. The [1500m theorem](../affine-grid/direction-cycle/quantitative-1500.md) covers larger c, and the [large-target sieve](README.md) covers m≥2⁴².

## The finite-plane coloring

Let q be prime, b≤q² and 1≤r≤q+1. Label b vertices by distinct points of the affine plane over the integers modulo q. Each pair of distinct points has one of q+1 directions. Choose any surjection from the directions onto r colors and give each edge the color of its direction. For any fixed direction there are q parallel lines. Any q+1 selected points contain two points on a common line of that direction. Thus every subset of more than q vertices sees all r colors.

Put g=c−m. For positive integers a,b let r=c−1−ab and L=ab−g=m−1−r. Suppose b<L, aq<L, gcd(L,a!)=1, b≤q² and 1≤r≤q+1. Take two disjoint finite anchor classes of sizes a and b. Give the ab edges between the classes pairwise distinct private colors. Use the plane coloring with r fresh colors inside the second class. Give every other edge one baseline color. Since g>0 we have aq<L<ab, hence b>q. The full graph uses exactly 1+ab+r=c colors.

Every infinite subset contains infinitely many vertices outside the anchor classes. When it selects x and y vertices of the two classes, its palette has size 1+xy+z, where z≤r counts colors inside the second class. A palette of size m would give xy≥L>aq and hence y>q. The plane coloring forces z=r and xy=L. A factor 2≤x≤a has a prime divisor at most a and cannot divide L. The only remaining possibility x=1 would give y=L>b.

## Choosing the anchor sizes

Take W=24,576. The product of 1511, 1523, 1531, 1543 and 1549 exceeds 1500·2⁴²>g. Choose a prime a in this list which does not divide g. Use the last W consecutive integers b at or below floor((c−2)/a). The lower endpoint is positive at the stated threshold. Every b in this interval gives 1≤r≤aW.

For p<a, divisibility of ab−g excludes one residue class of b modulo p. The prime a itself cannot divide ab−g. Let P=9,699,690 be the product of the first eight primes, through 19. Write j for the index from 0 through W−1 in the window. The Chinese remainder theorem gives a single s modulo P for which the indices avoiding the first eight forbidden classes are Gₛ={j : gcd(s+j,P)=1}. Every remaining prime p excludes at most the largest number of elements of Gₛ in a single residue class modulo p. A lower bound for the valid choices of b is therefore

    |Gₛ| − Σ max_t |{j in Gₛ : j ≡ t (mod p)}|,

summed over all 235 primes 19<p<1549. Including all these primes remains conservative for a<1549. The [complete cyclic count](aligned-wheel.mjs) examines all 9,699,690 starts. This bound has minimum 21 and maximum 97. Its first minimum, s=5,712, has 4,206 initial candidates and at most 4,185 exclusions. We may choose b so that gcd(ab−g,a!)=1.

The cyclic count keeps a histogram of current residue counts for each prime. When the window moves one position, at most one entry leaves and one enters. A frequency table tracks the largest bin. A separate calculation builds each histogram from scratch at the minimizing start and other specified starts. Complete small-wheel tests compare both algorithms at the level of extrema and their locations. This is a particular upper bound for the primorial Jacobsthal function. [Costello and Watts](https://doi.org/10.1090/S0025-5718-2014-02896-2)

## Endpoints

Take the prime q=38,068,249. It exceeds 1549W=38,068,224, and q²=1,449,191,581,926,001 exceeds 2⁴². Since a>1500 we have b<1500m/a<m<q². With M=1549(q+W)+2=59,005,785,927,

    L=m−1−r ≥ M−1−1549W = 1549q+1 > aq.

For every allowed a we have (a−1500)M>a(aW+1). Thus L≥m−1−aW>1500m/a>b. All hypotheses of the finite-plane construction hold.

Run `node aligned-wheel.mjs` and `node field-directions.mjs` for the [wheel counts](aligned-wheel.json) and [field arithmetic](field-directions.json). The latter checks primality, the endpoint inequalities, and every subset of q+1 points in the planes of orders 2, 3 and 5. The parallel-line argument proves the direction property for every prime q. Native Lean formalization is pending.

Ranđelović established the all-c statement for sufficiently large m. His Section 2 uses private bipartite edges and random internal colors to force saturation on large subsets. Here parallel classes provide deterministic saturation and the cyclic sieve supplies the explicit range. [Ranđelović, Section 2](https://arxiv.org/html/2512.04233v1#S2)
