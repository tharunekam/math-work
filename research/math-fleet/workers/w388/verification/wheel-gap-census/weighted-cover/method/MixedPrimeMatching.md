# Simultaneous residue choices and disjoint pairs

## Exact criterion on a short interval

Fix an interval I, a partial assignment of residue classes, and its surviving points S. Suppose the primes 2 and 3 already have assigned classes. Write Q for the m remaining primes and assume every one exceeds 3. If the span of I is less than six times the smallest prime in Q, every residue class of every q in Q contains at most two survivors.

Indeed, any two such survivors differ by an even positive multiple of q because they have the same parity. Three in increasing order within span less than 6q would have to be a, a+2q, a+4q. These three represent all the classes modulo 3. One would have been removed by the fixed class for 3. A pair differs by either 2q or 4q, so its endpoints represent different surviving classes modulo 3.

Form the graph on S with one edge of color q for each pair congruent modulo q. Edges of one color are disjoint. The graph is bipartite by residue modulo 3. Let ν be the maximum number of pairwise disjoint edges with pairwise distinct colors. If parallel edges occur, include each eligible color. There is an integral completion covering all S exactly when

    |S| ≤ m + ν.

To see necessity, assign each covered point to one of its covering primes. Every prime owns zero, one or two points. The two-point owner blocks give disjoint edges of distinct colors, so at most m+ν points are covered. Conversely choose ν disjoint edges with distinct colors, assigning each witnessing prime its selected class. Use the remaining primes on single uncovered points. This covers min(|S|, m+ν) or more; the necessity argument gives equality for the maximum covered cardinality. The usual Chinese remainder theorem realizes the final independent prime choices by one translation. The same counting statement holds whenever each free class meets at most two points.

There is a fractional version. Give each edge e a nonnegative mass x_e, subject to incident mass at every vertex and total mass in every color at most one. Write ν* for the maximum total edge mass. A fractional cover of all S by free classes, with at most one unit of budget per prime, exists exactly when |S|≤m+ν*. For sufficiency use the edge masses on the corresponding classes. There remain |S|−2ν* units of demand and m−ν* units of budget. Any prime can serve any individual point by its containing class, so assign the remaining demands fractionally across these budgets. Any extra coverage of a second point is harmless.

For necessity, reduce each point's contributions to total exactly one. A class with two served points contributes a and b units, each bounded by the mass placed on that class. Retain min(a,b) as edge mass. This respects both vertex and color capacities. The two points receive a+b ≤ class budget + min(a,b), and a singleton receives at most its class budget. Summing gives |S|≤m+ν*. In particular a graph can forbid an integral completion while admitting a fractional cover, which rules out every strict nonnegative weighted terminal certificate.

## A partial assignment of the actual 37-sieve

Use all integers from 0 through 42. The fixed (prime, residue) assignments are

    (2,1), (3,2), (5,3), (7,3), (29,6), (31,5), (37,3).

The exact eight surviving positions are 0, 4, 12, 16, 22, 30, 34, 42. The five free primes are 11, 13, 17, 19, 23. These two lists partition all primes through 37. Translating every point and every assigned class by one gives the equivalent interval from 1 through 43.

| Free prime | Two-point classes among the survivors |
| ---: | --- |
| 11 | {0,22}, {12,34} |
| 13 | {4,30}, {16,42} |
| 17 | {0,34} |
| 19 | {4,42} |
| 23 | none |

In each of the two components there are three edges. The two outer edges share a color, and the middle edge touches both outer edges. An integral matching therefore uses at most one edge per component. Five primes can cover at most 5+2=7 of the eight points. On the other hand give each of the following classes half a unit, listed by prime and its two residues.

| Prime | First residue | Second residue |
| ---: | ---: | ---: |
| 11 | 0 | 1 |
| 13 | 4 | 3 |
| 17 | 0 | 12 |
| 19 | 4 | 16 |
| 23 | 22 | 7 |

Every survivor receives exactly one unit and every prime spends one unit. For any nonnegative weighting, sum the ten selected class weights. This counts the total weight of the eight survivors exactly twice. For each prime its two selected weights have sum at most twice its maximum class weight. Division by two proves that the strict weighted test always fails.

## Unbounded additive obstruction for this certificate method

For each positive even k, there exists a partial assignment of prime residue classes in a canonical primorial with 4k survivors and 5k/2 free primes for which a fractional cover exists but every integral completion leaves at least k/2 survivors uncovered. All its nontrivial pair edges can have length exactly twice their color. Here are the construction and existence argument.

Let D be the product of the primes at most 4k. Choose 2k distinct primes in one residue r modulo D, larger than D, all in an interval [T,1.01T], and with no three-term arithmetic progression among them. T can be taken as large as desired. For completeness, for any fixed target count there are arbitrarily large dyadic bands containing more than that many primes; a uniform bound in all sufficiently large bands would make the sum of reciprocal primes converge. Subdividing a band into a fixed number of short multiplicative intervals and the residue classes modulo fixed D leaves arbitrarily many candidates in one short interval and one class. Selecting 2k progression-free primes avoids finitely many forbidden values at each greedy step, bounded in advance in terms of k.

Group the primes into pairs q_i < p_i. Choose distinct offsets a_i that are multiples of D in [0,0.01T]. In component i take the four positions

    a_i,  a_i+2(p_i−q_i),  a_i+2q_i,  a_i+2p_i.

The offsets can be chosen to avoid coincidences and every cross-component difference equal to ±2 times any selected prime. For each previous position, each new offset-independent displacement and each selected prime this excludes finitely many individual offsets, with a bound depending only on k. The allowed multiples of D in the interval become arbitrarily numerous as T grows. All positions have the same parity, and the span is at most 2.03T < 4T. Hence two positions in one selected residue class must differ by exactly 2 times its prime. Inside a component q_i gives the two outer edges, while p_i gives the edge from a_i to a_i+2p_i. The only remaining possible cross-pair has half-length 2q_i−p_i. It is positive here and is excluded by progression-freeness. Differences within the two left or two right points are less than T. Add k/2 dummy free primes above the entire span; each can cover at most one point.

Thus maximum integral matching size is k. In the fractional matching, put half a unit on each of the 3k edges, consuming 3k/2 units. The remaining point demands total k, exactly the unused free-prime budget. This gives a full fractional cover as above. Integral completions cover at most 5k/2+k=7k/2 of the 4k points.

To realize exactly those survivors in an actual partial assignment, note that every prime at most 4k has at most two of its classes occupied, namely 0 and 2r modulo that prime. At 2 there is just one occupied class. Every larger prime has more than 4k classes. Thus the candidate set is admissible. For each other position in the finite encompassing interval choose a distinct prime larger than the span and all free primes and fix its class to remove that position alone. Up to the largest prime used, fix every other prime outside the prescribed free set to a class missing the candidate set. All selected points survive and every other point is removed. The construction gives an obstruction to one-step weighted certificates at arbitrarily large integral deficiency. It computes neither the maximum length of a primorial gap nor an asymptotic order for Y(x).

## Deep weighted trees despite a vanishing sum of free reciprocals

There is a strengthened family for every positive k divisible by eight. Keep the 2k nontrivial primes and use 3k/4 dummy primes above the whole interval. Now m=11k/4. An integral assignment leaves at least 4k−(m+k)=k/4 points uncovered. Initially the displayed half-edges form a fractional matching of mass 3k/2.

After fixing any t free primes to any residues, discard their colors from this half-edge matching. Each color carried at most one unit, so the remaining fractional matching, still considered on the entire original set of 4k points, has mass at least 3k/2−t. There are m−t free prime budgets. Whenever t≤k/8,

    (m−t) + (3k/2−t) ≥ 4k.

The fractional criterion therefore covers all the original points using only the remaining primes. This also covers the subset that survived the t assignments. No node through depth k/8 can be a strict weighted terminal, irrespective of the chosen primes and residues. Every query has at least T children. Count each residue outcome as a separate child even if multiple empty or equivalent residue classes lead to the same remaining set. This measures terminal occurrences in a tree, excluding any merging into a directed acyclic graph. Any complete adaptive tree from this partial assignment has at least T^(k/8+1) terminal occurrences. The initial sum of reciprocals of the free primes is at most 11k/(4T), which can be made arbitrarily small for fixed k.

The encompassing primorial cutoff X can be chosen at most T², rounding T up to an integer first if needed. There are enough distinct primes between 3T and T² to fix away all other positions and to supply the dummy primes. An elementary count follows from the largest binomial coefficient in row 2n. It is at least 4^n/(2n+1). For each prime p its p-part in that coefficient is at most 2n: the exponent is a sum of at most floor(log_p(2n)) terms of the form floor(2n/p^j)−2floor(n/p^j), each zero or one. Thus the coefficient is at most (2n)^π(2n), giving π(T²) much larger than T for large T. As k ranges through multiples of eight, these particular impossible partial assignments have no uniform polynomial bound in X on the size of a complete-prime-query tree with strict weighted leaves. The theorem concerns the specified residual problems. Their short intervals can admit different successful assignments when the fixed classes are released.

The 37-sieve example has a separate Lean source with the original fixed residue predicates and a semantically verified finite-state certificate for the five choices. The all-k construction and general matching equivalences above are mathematical proofs.
