# The exact atomic-event criterion at the odd binary profile order

For odd k≥5 let K=k(k−1)/2. Put n=13 for k=5. For odd k≥7 put h=k−2, u=(k−5)/2 and n=(3k−5)(2^u+1)+1. This is the order required for the mixed-fiber upper bound on rank k−3 to force a contradiction by a Ramsey lower bound. On the complete graph of order n, independently color every edge red with the same probability p in (0,1). Take one all-red event and one all-blue event for every k-set, joining opposite events exactly when the underlying k-sets overlap in two or more vertices. Their per-color degree is

    D = C(n,k) − C(n−k,k) − k C(n−k,k−1) ≥ K C(n−k,k−2).

The lower bound counts intersections of exactly two vertices. These are the ordinary lopsided local lemma inequalities for mutually inconsistent atomic events (Erdős–Spencer). The 1977 Ramsey lower bound using the ordinary local lemma is due to Spencer. The argument below examines feasibility of the inequalities at these orders. It places no upper bound on the actual Ramsey numbers.

## Symmetrizing arbitrary individual charges

Give each red or blue event a charge in (0,1). The event inequalities have the form P(R)≤x_R∏_{B∼R}(1−y_B) and P(B)≤y_B∏_{R∼B}(1−x_R). Multiply all red inequalities and take the geometric mean over red events. Each blue charge occurs exactly D times and the two classes have equal sizes. By AM–GM, replacing the two geometric means by their arithmetic means gives

    p^K ≤ x(1−y)^D,       (1−p)^K ≤ y(1−x)^D,

where x and y are the respective mean charges. The same reasoning on the blue inequalities supplies the second inequality. Conversely the two constant charges realize these inequalities event by event.

## Optimization over all uniform edge biases

For K≥2 and D>1 integers, some p and two charges are feasible precisely when

    2^(−K) ≤ D^D/(D+1)^(D+1).

Write a=1/K and b=D/K. For fixed x,y in (0,1) the two closed upper bounds on p and 1−p have a common feasible p exactly when

    F(x,y) = x^a(1−y)^b + y^a(1−x)^b ≥ 1.

On the square boundary F≤1. If a feasible interior point exists, either F has maximum >1 attained inside, or the feasible point itself is an interior maximum of value 1. We show every interior local maximum is symmetric. At an interior critical point, multiply the two first-derivative equations to get (1−x)(1−y)=D²xy. Interchanging x,y if needed, we can parametrize its location by t≥0, with x/(1−x)=exp(t)/D and y/(1−y)=exp(−t)/D. Set L=log((1−y)/(1−x)). Then L(0)=0, L′=x+y, L″=(x−y)(1−x−y)>0 for t>0. Indeed the product of the two odds is less than one. It follows that L(t)/t is strictly increasing on t>0.

Along this curve let A=x^a(1−y)^b and B=y^a(1−x)^b. The derivative divided by a is A[(1−x)+Dy]−B[(1−y)+Dx]. The ratio of the latter bracket to the former is exp(t), and A/B=exp(2at+(b−a)L). Thus at t>0 the derivative has the same sign as (b−a)L(t)/t−(1−2a), which strictly increases. A stationary point there is a strict minimum on this curve. Consequently an interior maximum has t=0 and x=y=1/(D+1). Substitution proves necessity, and p=1/2 with these charges proves sufficiency, including equality.

By the binomial theorem, (1+1/D)^D≥2. Therefore D^D/(D+1)^(D+1)<1/(2D). We now show 2D≥2^K. For k=5 the degree is 881 and K=10. For k≥7,

    n−k−h+1 = (3h+1)2^u+h+1 ≥ 3h·2^u,
    h! C(n−k,h) ≥ (3h·2^u)^h,
    8^h h! ≤ 3h(3h)^h,        K ≥ 3h,        K=uh+3h+1.

For the factorial inequality, summing log(j) for 1≤j≤h under the endpoint integral gives h!≤e h(h/e)^h. Since 8/3≤e≤3, multiplication by 8^h gives 8^h h!≤3h(3h)^h. These lines give 2D≥2K C(n−k,h)≥2^K. This excludes all choices of uniform edge probability and even individually varying charges in the original lopsided product criterion throughout the asserted odd range.

## A dependency-graph obstruction at every odd k≥187

For any event with D neighbors of the opposite color the induced subgraph on the center and neighbors is a star. Let q be its central probability and r its common leaf probability. Any criterion that deduces positive avoidance solely from the dependency graph and these marginals must require q<(1−r)^D. To see this, take D independent Bernoulli leaves of probability r. If q≥(1−r)^D, choose the central event to contain all outcomes with no active leaf, extending by an independent coin to reach mass q. All outcomes then lie in an event. This abstract family admits the star even as an ordinary dependency graph. Extend it by independent events with the remaining prescribed marginals, obtaining a counterexample on the full specified conflict graph. This is also its induced-star Shearer polynomial.

For p≥1/2 use a blue center. Its necessary inequality gives

    D < K·[−log(1−p)]/[−log(1−p^K)]
      ≤ K log(2)/[−log(1−2^(−K))] < K log(2)·2^K.

Indeed the ratio [−log(1−p^K)]/[−log(1−p)] increases. The ratio of the derivatives is K/(1+p^(−1)+⋯+p^(−(K−1))), an increasing function; the ratio of the two integrals from 0 to p is an increasing weighted average. For p≤1/2 interchange the colors. A balanced coloring therefore gives the weakest necessary star inequality over all uniform biases.

The exact finite integer checker shows C(n−k,h)≥0.694·2^K at every odd k from 187 through 417. At 185 it checks D/[K(2^K−1)]<0.693147, so the strict balanced star criterion still holds at 185. Use the elementary log bounds 0.693147<log 2<0.694, obtainable from six terms of 2∑3^(−2j−1)/(2j+1) and the remaining geometric upper bound; also −log(1−x)≤x/(1−x).

For all h≥416, summing the increasing function log j under the endpoint integral gives h!≤e h(h/e)^h. Therefore

    D/(K·2^K) ≥ (3e/8)^h/(2eh) ≥ (4077/4000)^h/(6h).

Here 2.718<e<3 follows from the first seven exponential series terms and a geometric tail bound. The checker verifies 4077^416≥6·416·4000^416. The lower bound stays at least one because 4077h≥4000(h+1) for h≥416. Together the two ranges prove that every odd k≥187 violates the star necessity for every uniform p.

The count, the AM–GM reduction, the two-variable optimization and the induced-star argument apply to the specified event graph and uniform product measure. A Ramsey proof using the actual intersections and higher-order dependencies of the coloring events has information beyond this graph and its marginals. The scalar obstruction gives no implication that the rank bound or the diagonal Ramsey limit fails.

## Excluding the full Shearer region at every odd k≥5

The star cutoff alone misses some parameters. A conditional second moment closes the remaining range. Here the input from Shearer's theorem is that membership in the region of positive universal avoidance gives a probability law on event indicators in which the probability of a joint occurrence is the product of the corresponding marginals on each independent vertex set, and zero on every set containing a conflict edge. Scott and Sokal prove this in Theorem 4.1, equations (4.5)–(4.6). This auxiliary law differs from the original random edge coloring.

More generally, take any D-regular bipartite conflict graph with m vertices per side. Let the red and blue marginals be r and b, respectively. Under Shearer's extremal law all red indicators are mutually independent, as are all blue indicators. Adjacent red and blue indicators cannot both equal one. Write X and Y for their respective sums. Their variances are mr(1−r) and mb(1−b), while their covariance is −mD rb. Cauchy–Schwarz gives the necessary inequality

    D² rb ≤ (1−r)(1−b).                                          (1)

A stronger necessity uses the sigma-algebra generated by the red indicators. For a blue vertex v, its blue event is independent of all its red nonneighbors jointly, and excludes every red neighbor. Conditioning on a complete specification of the red indicators therefore gives

    E[1_v | red indicators] = b·1_{all red neighbors of v absent}/(1−r)^D.

Indeed both sides vanish when a neighbor occurs. When no neighbor occurs, divide the joint probability of the blue event and the specified nonneighbor pattern by the red pattern probability, using independence on the red side. The variance of the conditional expectation of Y is bounded by Var(Y). For two blue vertices v,w put t(v,w)=|N(v)∩N(w)|. Expanding the conditional second moment gives

    mb(1−b) ≥ b² Σ_{v,w} [(1−r)^(−t(v,w))−1].

The mean value of t(v,w) over all ordered blue pairs is D²/m, by counting ordered pairs of blue neighbors of a vertex on the red side. Convexity gives the necessary condition

    m b [(1−r)^(−D²/m)−1] ≤ 1−b.                                 (2)

For the atomic Ramsey graph use r=p^K, b=(1−p)^K and assume p≥1/2 by color symmetry. For odd k≥187 the star argument already applies. For the 90 odd parameters 7≤k≤185 the integer checker verifies D≥2·2^K and 12D≥K·2^K. Set p₀=(1+3/K)/2. For 1/2≤p≤p₀,

    rb ≥ 4^(−K)(1−9/K²)^K ≥ 4^(−K)(1−9/K).

Since K≥21, we get D²rb≥4(1−9/K)>1, violating (1). For p≥p₀, it suffices by the proved monotone star condition to test p₀. The first four binomial terms give

    (1+3/K)^K ≥ 4+(9/2)(1−1/K)+(27/6)(1−1/K)(1−2/K)>12

for K≥21. Consequently D p₀^K≥K; meanwhile −log(1−p₀)≤log(7/3)<1. Thus D[−log(1−p₀^K)]≥K>−K log(1−p₀), contradicting the strict star necessity.

For k=5, m=1287,D=881,K=10, and floor(D²/m)=603. In (2) use the lower bound

    (1−r)^(−D²/m)−1 ≥ (1+r)^603−1 ≥ Σ_{j=1}^4 C(603,j)r^j.

For i=2000,…,2599 take p∈[i/4000,(i+1)/4000]. Substitute the lower bounds r≥(i/4000)^10 and b≥((3999−i)/4000)^10 in b[1+m Σ_{j=1}^4 C(603,j)r^j]. Exact integer arithmetic gives a strict lower bound greater than one on every one of these 600 closed intervals. The smallest lower bound occurs at i=2000, with excess greater than 0.0024. At p=13/20 the exact integer comparison (7/20)^10≥[1−(13/20)^10]^881 excludes the star. Its monotone necessary condition handles every larger p.

Taken together, the actual red/blue atomic marginals lie outside the full Shearer region at every odd parameter k≥5 of the stated profile orders, for every uniform red edge bias. Under Shearer's sharpness theorem, another event family with the same specified dependency graph and marginals can have zero probability of avoiding all its events. The original random graph can still admit a coloring that avoids every event.

## A lower bound on variation for unequal edge probabilities

Allow each of the E=C(n,2) edges to have its own independent red probability p_e∈(0,1). Write r_S=∏_{e⊂S}p_e and b_T=∏_{e⊂T}(1−p_e) for the atomic marginals. Define V to be the average, over all edges, of −log(4p_e(1−p_e)). A necessary condition for the Shearer region is

    V > (2/K) log(D/2^K).                                         (3)

In the extremal law, standardize each event indicator to have variance one. Red indicators are pairwise uncorrelated, as are blue indicators. The cross covariance on an edge S∼T equals the negative of

    M_ST = sqrt[(r_S/(1−r_S))(b_T/(1−b_T))].

The other cross covariances vanish. The sum of the red standardized indicators divided by sqrt(m) has variance one, as does its blue counterpart. Cauchy–Schwarz gives (1/m)Σ_{S∼T} M_ST≤1. AM–GM over the mD summands then gives

    1 ≥ D [∏_S r_S/(1−r_S) · ∏_T b_T/(1−b_T)]^(1/(2m))
      > D [∏_e p_e(1−p_e)]^(K/(2E)) = D·2^(−K) exp(−K V/2).

Here each k-set occurs D times on its own side, and each underlying edge belongs to the fraction K/E of the k-sets. Taking logarithms proves (3).

At our odd orders the factorial estimate gives D/2^K≥[K/(2eh)](3e/8)^h. Consequently any sequence of feasible heterogeneous biases has

    liminf_{k odd→∞} k V ≥ 4 log(3e/8).

If max_e |p_e−1/2|→0, the uniform expansion −log(1−4δ²)=4δ²(1+o(1)) for δ=p_e−1/2 gives

    liminf_{k odd→∞} k · average_e (p_e−1/2)² ≥ log(3e/8).

In particular, bounds |p_e−1/2|≤c/sqrt(k) cannot work for all sufficiently large odd k when c<sqrt(log(3e/8)). The constant is approximately 0.13846. This conclusion also holds along subsequences of odd k tending to infinity.

At the other extreme, permitting unrestricted individual probabilities makes feasibility equivalent to actual existence of a coloring avoiding the cliques. Given such a coloring, assign each edge its prescribed color with probability 1−δ, where 0<δ<1/[e(D+1)]. Every candidate monochromatic event needs at least one wrong edge, so its marginal is at most δ. The symmetric lopsided local lemma then applies. Conversely, feasibility of that criterion or membership in the Shearer region gives positive avoidance for the actual product measure.

## How many strongly biased edges are necessary

Fix c≥0 with L=log(3e/8)−c²>0. Let ε_k be the fraction of the E edges for which |p_e−1/2|>c/sqrt(k). Even if these exceptional edges have probabilities arbitrarily near zero or one, feasibility implies

    liminf_{k odd→∞} k ε_k ≥ x_L,
    where 1+(1−x_L)log(1−x_L)/x_L = L and 0<x_L<1.

For c=0, x_L is approximately 0.037854586. Thus even using arbitrarily strong biases requires order n²/k exceptional edges. Both ingredients of this argument are finite.

First let F be the family of clean k-sets, those with no exceptional edge, and f=|F|/m. Restrict the normalized covariance test to the red and blue copies of F. For every S∈F,

    sqrt(r_S b_S) ≥ t := 2^(−K)(1−4c²/k)^(K/2)

once k>4c². In the oriented clean conflict pairs P, each S has the same red and blue incidence degree by symmetry. Thus AM–GM yields (1/|F|)Σ_{(S,T)∈P}M_ST > t |P|/|F| whenever F is nonempty; each S conflicts with its opposite copy. For each underlying edge e let z_e count the members of F that contain e. Then

    K |P| ≥ Σ_e z_e² ≥ (K|F|)²/E.

The first inequality counts the common edges of a pair in P, at most K, and the second is Cauchy–Schwarz. The normalized covariance bound and mK/E=C(n−2,k−2) give

    f C(n−2,k−2) t < 1.

When F is empty this holds directly. The factorial estimate for C(n−k,h), and hence for the larger C(n−2,h), shows limsup log(f)/k ≤ −L, with log(0)=−∞.

For the opposite inequality, take the graph whose edges are the nonexceptional pairs and let u=1/n+(1−1/n)ε_k. Write c_j for its number of j-cliques. The classical Moon–Moser clique ratio gives, whenever the right side is positive,

    (j+1)c_(j+1)/c_j ≥ n(1−j u).

For completeness, the common-neighbor counts d(Q) of the (j−1)-cliques satisfy Σ_Q d(Q)=j c_j. For a j-clique R, the sum of d(Q) over its j faces Q is at most n+(j−1)d(R): a vertex adjacent to all of R contributes j, and any other contributes at most one. Summing over R and using Cauchy–Schwarz gives j²c_j²/c_(j−1)≤n c_j+(j−1)(j+1)c_(j+1). Starting at 2c_2/c_1=n(1−u) proves the displayed inequality by induction. If (k−1)u<1 it implies

    f = c_k/C(n,k) ≥ k! c_k/n^k ≥ ∏_{j=1}^{k−1}(1−ju).

On a subsequence for which k ε_k tends to x<1, k u tends to the same x since n grows exponentially. The logarithm of the last product divided by k tends to ∫₀¹ log(1−x t)dt=−[1+(1−x)log(1−x)/x], interpreted continuously at x=0. Combining with the covariance upper bound and using the strict increase of −∫₀¹ log(1−x t)dt proves the stated necessary condition. The factor from the Moon–Moser step is attained in the with-replacement normalization by balanced complete multipartite graphs; the overall necessary bound need not be sharp.

## Verification and prior work

The accompanying dependency-free JavaScript computes the exact conflict degree by subtraction and cross-checks its exactly-two-overlap lower bound. It uses integer comparisons throughout. The independent Python verifier reconstructs degrees by summing the positive intersection terms. Both programs check the rational bias intervals. The algebraic, probabilistic and calculus arguments in this note are mathematical proofs. A pinned Lean acceptance for the complete optimization and star argument has not been obtained.

- Lopsided lemma statement and its product criterion: Yufei Zhao, MIT 18.226, section 6.5, https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec10-14.pdf
- Dependency-graph and independence-polynomial formulation: Alexander Scott and Alan Sokal, https://people.maths.ox.ac.uk/~scott/Papers/lovasz.pdf
- Classical Ramsey local-lemma lower bound of Joel Spencer (1977): Yufei Zhao, section 1.1, https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec01-02.pdf

- Classical Moon–Moser clique ratio: J. W. Moon and L. Moser, *On a problem of Turán*, Publ. Math. Inst. Hung. Acad. Sci. 7 (1962), 283–286; for the precise ratio and proof, see also https://kostochk.web.illinois.edu/math581/581Lec39-F23.pdf .

The four named declarations in RamseyOddAtomicBoxes.lean isolate the 600 integer box predicates, the implication for each index, and the terminal integer star inequality. Its workflow runs stock Lean 4.33.1 and records exact axiom messages separately from the analytic argument.
