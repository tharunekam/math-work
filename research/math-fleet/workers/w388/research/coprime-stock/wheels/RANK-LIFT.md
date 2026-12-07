# Lifting maximum spans of consecutive wheel gaps

For a positive modulus P, let (a_j) be the increasing periodic sequence of all integers coprime to P. Write G_r(P)=max_j(a_(j+r)−a_j) and g_r(P)=min_j(a_(j+r)−a_j), for r≥1. Both extrema use one full period of starting units. G_r(P) is precisely the least H for which every interval of H consecutive integers contains at least r units. The deficient interval witnessing a maximum runs from a_j+1 through a_(j+r)−1.

The pinned Lean module proves the union bound for the actual list of residue rows, the surviving-rank inequality, and the six-step quotient spacing used below. Its original exit-zero receipt is archived alongside the source. The global CRT comparison and multiplicity formula below are mathematical deductions, and the enumerations are separate exact finite computations.

## Comparing several extra prime rows

Let R be a set of t distinct primes coprime to P. Then G_r(P∏R) ≥ G_(r+t)(P). Choose a deficient open interval for the old rank r+t. It contains r+t−1 old units. Assign one different new prime to each of t selected old units. The corresponding rows remove at least t units, leaving at most r−1. The Chinese remainder theorem realizes this assignment by one shift which is zero modulo P.

For an upper bound, choose a positive integer h_q for each fresh q, with h their sum. Use h=0 when R is empty. Suppose L=G_(r+h)(P) and q·g_(h_q)(P)≥L for every fresh q. In the half-open interval (a_j,a_(j+r+h)] all old units in one assigned q-class have the form c+qn. Their n coordinates avoid one class at every prime dividing P, hence a fixed translate of all those n coordinates consists of units modulo P. If there were h_q+1 such units, the extreme positions would differ by at least q·g_(h_q)(P), whereas positions in the half-open interval have difference strictly smaller than L. Thus all fresh rows together remove at most h subsequent old units, even when their removed sets overlap. Start at any new unit to get G_r(P∏R)≤G_(r+h)(P).

For P even one may take h_q=ceil(L/(2q)), provided these implicitly chosen allowances supply the displayed comparison. Equivalently, for any proposed h with Σ_q ceil(G_(r+h)(P)/(2q))≤h, one has the upper bound. Two positions removed by the same row are separated by at least 2q. When 6 divides P, three removed positions have total span at least 6q: three same-parity quotient positions in a length-four span occupy all classes modulo 3. These two bounds suffice for the finite replays.

In particular, whenever every 2q≥G_(r+t)(P) and P is even, the two inequalities coincide:
   
    G_r(P∏R) = G_(r+t)(P).

For fixed even P and s≥1, this realizes its exact s-th gap maximum as the ordinary Jacobsthal function of P times any s−1 sufficiently large, distinct fresh primes. The general version for arbitrary P uses q·g_1(P) in place of 2q. These are finite identities. They do not control maxima at the dyadic scale appearing in the cash problem by themselves.


## Exact number of maximizers at a stable extension

Let M_r(P) count attaining starting units in a single period. Under the same stability hypothesis L=G_(r+t)(P)≤q·g_1(P) for every newly adjoined q, one also has

    M_r(P∏R) = (r+t−1)(r+t−2)⋯r · M_(r+t)(P).

Indeed a new maximizing bracket has width L. Each row removes at most one interior old unit. If the old rank of that bracket were smaller than r+t, its width would be smaller than L, since the maximum old rank-m span strictly increases with m. Thus the old bracket is an old rank-(r+t) maximizer, and each of the t labelled rows removes a different one of its r+t−1 interior units. Conversely each labelled injection into those interior positions specifies one phase. A selected interior position cannot coincide modulo q with an endpoint or another interior position: their distance is strictly below L, and two such old units in the same q class would have distance at least q·g_1(P). This remains true when the endpoints themselves coincide modulo q. Distinct old starting units or distinct labelled choices give distinct new starts by CRT.

For 23# one finds G_3=58 with a unique start 223092841, the residue −29. Its interior units are −1 and 1, and the endpoints are −29 and 29. Adjoining 29 and 31 gives two ordinary maximal gaps of width 58. One row choice deletes −1 with 29 and 1 with 31; the other interchanges the rows. This explicitly tests the endpoint equality 2·29=58.

The general allowance bound yields another certificate when it is sharp. Any maximizing width-L new span must be an old rank-(r+h) maximizer, and each fresh row must hit its entire allowance, with the hit sets disjoint and the endpoints preserved. It therefore suffices to inventory the old maximizing brackets and test their possible lifts. The separate direct-gcd replayer found just two rank-16 maximizing brackets of length 136 on 19#. Across 23,29,31, six of their joint phases preserve ten gaps, with least start 30313047691. For rank nine, both old rank-15 maximizers of width 132 supply two new phases in total. Each old two-gap minimum equals six. This independently agrees with both full lifted enumerations on 31#.

## Fixed-span distributions below one deletion per row

For an integer s>0, let N_r(P,s) count the old starting units whose endpoint at distance s is the r-th following unit. Assume s≤q·g_1(P) for every fresh q. Let ν_q(s)=1 when q divides s and 2 otherwise. The complete rank distribution follows from finite differences:
```
N_r(P∏R,s) = Σ_(m=r)^(r+t) N_m(P,s) binom(m−1,m−r)
             × Σ_(i=0)^(m−r) (−1)^i binom(m−r,i)
                        ∏_(q∈R) (q−r+1−ν_q(s)−i).
```
To see this, take one old rank-m bracket of width s. Its m−1 interior units occupy distinct classes modulo each q and none shares its class with either endpoint. The two endpoints occupy ν_q(s) classes, so q−(m−1)−ν_q(s) residues delete no interior while keeping both endpoints. Choose the m−r distinct interiors to be deleted. Inclusion-exclusion counts all assignments of the labelled rows to those interiors or to the no-deletion choices, requiring that all selected interiors are used. This gives the formula, including the boundary at which the endpoints can coincide modulo q. Terms with no old bracket contribute zero. When m=r+t, the coefficient is (r+t−1)_t.

In the strict range, a single new prime has the usual gap-constellation recurrence: the old rank-r contribution is multiplied by q−r−1, and the old rank-(r+1) contribution by r. The equality boundary adds one survivor choice in the first coefficient when endpoints share a residue. Holt and Rudd's cycle-of-gaps calculations are relevant prior work. Our direct-gcd test checks all ranks for 50 spans across five small wheel extensions, including the equality endpoint in every case.

## Counting phases and replaying the maxima

For an old start a and endpoint b=a_(j+m), a fresh prime q chooses one old-coordinate class c. If c differs from a and b modulo q, it removes exactly the old interior positions congruent to c. For two fresh primes take the union of the two deleted subsets. The old endpoints give a new span of rank r precisely when that union has m−r elements. The joint choices of classes are in bijection with shifts a+tP in one new period. Solving tP ≡ −c (mod q) gives the least representative of each start. The allowed losses above give finite rank cutoffs that the programs check against the actual largest old span.

The one-prime program derives 23# from 19# and 29# from 23#. The two-prime program derives 23# from 17#, 29# from 19#, and 31# from 23#. An independently implemented three-prime lift constructs the old wheel by prime-by-prime replication instead of a segmented sieve; it collects congruence classes by their exact intersection mask, with a separate CRT phase table. It derives 29# from 17# and 31# from 19#. Its maximum, count and least phase agree for every quoted rank. At 31# even the older rank-16 maximum on 19# is 136, saturating the six-loss bound across all three new primes. The small outputs match the earlier independent streamed C++ and segmented-JavaScript censuses at 23#. The original direct enumerations through 23# are in the adjacent rank-census files. All three algorithms count through cyclic wraparound.

| New wheel | Rank | Maximum span | Attaining starts | First residue |
| --- | ---: | ---: | ---: | ---: |
| 29# | 1 | 46 | 2 | 417086647 |
| 29# | 7 | 96 | 4 | 234459193 |
| 29# | 8 | 100 | 8 | 48959191 |
| 31# | 1 | 58 | 2 | 74959204291 |
| 31# | 8 | 116 | 224 | 1436319827 |
| 31# | 9 | 132 | 2 | 83047229207 |
| 31# | 10 | 136 | 6 | 30313047691 |

The rank-10, 31# example attains the general four-loss upper bound. Start at 30,313,047,691. The 23# unit offsets through 136 are 0,12,16,28,36,42,58,66,70,72,76,90,106,108,136. The 29 row removes offsets 12,70 and the 31 row removes 28,90. The old rank-14 maximum equals 136, so no new rank-10 span can be larger. The modulus at 31# is 200,560,490,130 with 30,656,102,400 units.

Holt and Rudd study lifting cycles of gaps and counting constellations in Eratosthenes sieve. Costello and Watts describe earlier computational work on ordinary primorial Jacobsthal maxima. Here the measured quantities use the full r-th-span maximum paired to the dyadic reserve, together with the counts and attaining phases. No literature priority is asserted.

- F. B. Holt and H. Rudd, *On small gaps among primes*, https://arxiv.org/abs/1312.7569
- F. Costello and P. Watts, *An upper bound on Jacobsthal's function*, Math. Comp. 84 (2015), 1389–1399, https://doi.org/10.1090/S0025-5718-2014-02896-2
