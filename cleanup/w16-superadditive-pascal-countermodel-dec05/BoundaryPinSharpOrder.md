# Sharp order of the final arbitrary-pin obstruction

Independent continuation of BoundaryPinObstruction.md on the existing disjoint cleanup scope. This is a written proof, not a Lean verdict or a statement about the actual Ramsey numbers.

For integer p≥2 let F(p) be the largest N admitting a complete red/blue graph with these three properties:
* every p-set has at most p+1 common red neighbors outside itself;
* every p-set has at most p+1 common blue neighbors outside itself;
* every two disjoint p-sets S,T have at most one outside vertex red to S and blue to T.

The previous polynomial upper bound implies finiteness. The following gives the exact growth order, with a factor-four gap in the leading constants:

    1/16 ≤ liminf F(p) (log p)^2 / p^3
         ≤ limsup F(p) (log p)^2 / p^3 ≤ 1/4.

All logarithms below are natural.

## Upper bound: sample actual pins without replacement

Take any admissible graph. By interchanging colors if necessary, at least half of its vertices have red degree ≤(N−1)/2. Denote this set by A, M=|A|≥N/2. Let d be its average red degree.

For distinct u,v∈A let r,b be the numbers of common red and common blue neighbors, respectively, outside the pair. With e the red-edge indicator, the four-pattern partition gives

    b = N−2−deg_R(u)−deg_R(v)+2e+r ≥ r−1.

If r≥p+1 then b≥p. Choose p red-common and p blue-common vertices; these sets are disjoint and both u and v satisfy their mixed pin constraints. This contradicts the third property. Therefore r≤p for all distinct u,v∈A.

For each vertex w of the graph let a_w=|A∩N_R(w)|. The ordered-pair identities give

    ∑ a_w = Md,
    ∑ a_w² ≤ Md+p M(M−1).

Cauchy–Schwarz and d≤(N−1)/2≤M give

    d² ≤ N(d/M+p(1−1/M)) ≤ N(p+1).

Now assume M≥p and choose a uniformly random p-subset P⊂A. Let X count all vertices w with no red edge to any vertex of P. Every vertex counted outside P is blue to all of P, so X≤2p+1, including the at most p possible counted vertices within P. For each w, the probability of being counted is

    choose(M−a_w,p)/choose(M,p)
    ≥ (max(0,1−a_w/(M−p+1)))^p.

Indeed, if a_w>M−p+1 the right side is zero. Otherwise all p factors of the sampling-without-replacement product are nonnegative and each is at least 1−a_w/(M−p+1). The case of equality at the endpoint is also valid. The function x↦max(0,1−x)^p is convex for p≥1. Jensen's inequality and the incidence sum imply

    2p+1 ≥ E X ≥ N (max(0,1−Md/[N(M−p+1)]))^p
                  ≥ N (max(0,1−z))^p,

where z = (M/(M−p+1)) sqrt((p+1)/N). This is a new explicit finite necessary inequality for arbitrary-pin realizability, independent of any randomness assumption on the graph.

Fix c>1/4 and suppose N≥c p³/(log p)² along an infinite sequence of p tending to infinity. Then M≥p eventually, M/(M−p+1)=1+o(1), and z=o(1) uniformly along that sequence. Taking logs,

    log(N/(2p+1)) ≤ −p log(1−z)
                  ≤ (1+o(1)) p sqrt((p+1)/N)
                  ≤ (1+o(1)) (log p)/sqrt(c).

But the left side is at least 2 log p−2 log log p+O(1). Dividing by log p and taking the limit forces 2≤1/sqrt(c), a contradiction. This proves limsup≤1/4. Notice that only one pure-color pin cap was used after choosing A; no degree lower bound was needed.

## Lower bound: genuine graphs with all three tests

Fix 0<c<1/16 and choose a real a with 4<a<1/sqrt(c). Set N=floor(c p³/(log p)²) and q=a log p/p. For all sufficiently large p, 0<q<1 and N≥2p+2. Color every edge red independently with probability q, blue otherwise.

For a fixed pair u,v, the number of common red neighbors is Bin(N−2,q²), with mean μ≤c a² p. Put θ=c a²<1. Exponential Markov at t=log(1/θ)>0 yields

    Pr(common red count≥p) ≤ exp(p(1−θ+log θ)).

The coefficient in parentheses is strictly negative (log θ<θ−1). A union bound over fewer than N² pairs tends to zero since log N=O(log p). Thus with probability tending to one every pair has at most p−1 common red neighbors. For p≥2 this implies the first cap, since any p-set includes a pair, and implies the third cap: two vertices satisfying the mixed constraints would share the p red pins as common red neighbors.

It remains to enforce the blue cap. A violation implies disjoint sets P,Q of sizes p and p+2 with every cross edge blue. For each fixed pair of sets its probability is (1−q)^{p(p+2)}≤exp(−q p(p+2)). The union bound, allowing the overcount of nondisjoint choices in the combinatorial prefactor only, is

    Pr(blue cap fails) ≤ choose(N,p) choose(N,p+2) exp(−q p(p+2))
      ≤ (eN/p)^{2p+2} exp(−a(p+2) log p).

The logarithm of the right side is (4−a+o(1))p log p, which tends to negative infinity. With probability tending to one both desired events hold simultaneously; hence an admissible graph exists. Taking c arbitrarily close to 1/16 proves liminf≥1/16.

## What this closes and what it does not

The earlier O(p³) obstruction is now asymptotically tight in order up to the logarithmic improvement and a factor-four leading-constant gap. In particular F(p)=Theta(p³/(log p)²). The lower construction is a genuine graph, but the tested conditions involve arbitrary pins, not monochromatic pin cliques. It need not contain forbidden cliques and makes no claim about the actual Ramsey-critical graph or thresholds. This quantifies exactly the strength of the final three arbitrary-pin tests used by the separate oscillating-countermodel project. It supplies no separated-scale estimate for true Ramsey numbers, no value for the root limit, and no solution to either parent hole.

Verification status: elementary written proof, independently checked by direct algebra in this continuation; no parallel reviewer or Lean kernel receipt for this asymptotic result. Existing BoundaryPinAlgebra.lean is a separate pending finite scalar check, not a formalization of this note.
