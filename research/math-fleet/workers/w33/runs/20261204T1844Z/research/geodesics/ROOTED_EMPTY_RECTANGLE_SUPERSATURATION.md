# A quantitative count of rooted empty rectangles for arbitrary square-free graphs

Let H be any C4-free subgraph of the n-dimensional cube (n≥1), with edge density ρ relative to the entire cube. For a vertex x, define a loopless simple graph E_x on the n coordinate directions: i and j are joined when the whole coordinate square in directions i,j through x contains no edge of H. A rooted empty (s,t)-rectangle consists of a vertex x and two disjoint ordered tuples of distinct directions A=(a₁,…,a_s), B=(b₁,…,b_t) with every a_i b_j in E_x. It does not require an empty square on directions from the same tuple or a wholly empty subcube.

For fixed positive integers s,t, put β=2ρ−1 and η=max(β²−1/n,0). If x is uniform and all s+t direction draws are independent uniform with replacement, then

    P(all directions distinct and all st mixed squares empty at x)
       ≥ max(0, η^(st) − binom(s+t,2)/n).                         (1)

Thus along any fixed density gap |ρ−1/2|≥δ>0, the limiting lower bound for the fraction of labeled rooted configurations satisfying the rectangle condition is (2δ)^(2st). Multiplying (1) by 2^n n^(s+t) gives a count, with the natural orientations and labels. This is not merely existence of a single empty configuration in a globally optimal cube: it applies to every square-free graph. It is not a bound against a full four-cycle in H.

## The three inequalities

Let σ_i(x) be +1 on retained i-edges, −1 elsewhere, and h(x)=Σ_i σ_i(x). Then E h=nβ. Write γ_x=2e(E_x)/n², including the zero diagonal in its density convention. The four-corner identity from HEREDITARY_DEFECT_CLIQUES_AND_EMPTY_RECTANGLES.md gives E σ_iσ_j=P(empty ij square)−P(opposite-two ij square) for i≠j. Consequently

    n²β² ≤ E h² ≤ n + n² E γ_x.

This proves E γ_x≥η, including β of either sign.

For any fixed loopless graph G on [n] with a_{uv} its adjacency indicators and density γ=n^(−2)Σ_{u,v}a_{uv}, let U₁,…,U_s and V₁,…,V_t be independent uniform directions. Conditional on the U tuple, let Z(U)=E_v ∏_{i=1}^s a_{U_i v}. The probability that all st edges are present is E_U Z(U)^t. Twice applying convexity of a positive integer power on [0,1] gives

    E_U Z(U)^t ≥ (E_U Z(U))^t
      = [E_v (deg(v)/n)^s]^t ≥ γ^(st).

Apply this pointwise to G=E_x and average over x. A further Jensen inequality gives probability ≥(E γ_x)^(st)≥η^(st). Among s+t independent draws, the chance of any collision is at most binom(s+t,2)/n. Subtract this probability to obtain (1). Cross-tuple collisions in fact cannot satisfy the loopless edge condition; allowing them in the union bound is harmless.

## A finite density bound from forbidding the pattern at most roots

Let ζ be the fraction of vertices x at which E_x contains a copy of K_{s,t} with distinct vertices. At each other root, any s distinct directions have at most t−1 common neighbors, since a common neighbor is outside the s-set in a loopless graph. Count common neighborhoods of s-sets in two ways:

    Σ_v binom(deg(v),s) ≤ (t−1) binom(n,s).

Write u_+=max(u,0). For each integer d≥0 one has (d−s+1)_+^s ≤ s! binom(d,s). Integer-power convexity then gives

    n (average degree − s+1)_+^s ≤ (t−1) n^s,
    γ_x ≤ (s−1)/n + ((t−1)/n)^(1/s).

At the exceptional ζ fraction of roots use γ_x≤1. The signed-row estimate above yields the two-sided bound

    |2ρ−1|² ≤ s/n + ((t−1)/n)^(1/s) + ζ.                         (2)

In particular, if s,t are fixed and ζ→0, then ρ→1/2; if ζ=0 identically, (2) provides the explicit finite rate. For any fixed δ>0, positive density surplus forces many exceptional roots, as well as the positive labeled-rectangle count from (1). All statements are about a required pattern of missing edges. They do not yield a contradiction to global extremality, which is the remaining question.
