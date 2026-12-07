# Fractional moments of all cancelled prime factors in the ordinary Euler prefix

Let m=∏_{p≤H}p^{Bₚ} where the bits are independent with probabilities 1/p. If φ(m)/m=c/d is reduced, then G=m/d=gcd(m,φ(m)). For every 0<α<1,

    E G^α = (log H)^o(1).

More quantitatively, for any 0<β<1−α,

    log E G^α ≪_{α,β} (log log(3H))^(1/(1+β)).                    (1)

Thus for every fixed u>0, P(G≥H^u)≤H^(−u+o(1)) in the logarithmic-exponent sense. No restriction on the size of m is imposed. In any event E_H of mass ≳1/H, the conditional probability of G>H^(1+ε) tends to zero for every ε>0. This includes a bounded nondegenerate rescaled window about every finite positive derivative centre of the infinite Euler law, even though G uses only its prefix through H. The result is unconditional and applies to other events of the indicated mass as well.

## Marked-prime divisibility trees

A prime q divides G exactly when B_q=1 and some selected p satisfies q|(p−1). For the moment keep only q>Y, where 2≤Y<H; denote their product by G_{>Y}. Expand G_{>Y}^α as a sum over subsets S of these primes with product weights ∏_{q∈S}(q^α−1). For each q∈S choose one marked parent p with q|(p−1), for example the smallest such p. Every chosen edge points to a larger index. Vertices in S have exactly one outgoing edge and the remaining vertices are uncharged roots. This is a forest on distinct marked primes, with every root having at least one descendant. For a fixed configuration its probability is bounded above by the probability that its vertices are marked, namely ∏_{vertices p}1/p. Dropping canonicity and inter-tree disjointness after inserting these weights only increases the sum: the original forest monomials are still present with their exact independent-product weights.

For each prime p define, recursively from smaller primes,

    T_Y(p) = ∏_{q prime, q|p−1, q>Y} (1+q^(α−1) T_Y(q)).

A charged nonroot contributes (q^α−1)/q ≤ q^(α−1), along with any tree below it. A root contributes 1/p and must have a nonempty child set. Consequently the whole sum is bounded by

    E G_{>Y}^α ≤ ∏_{p≤H} (1+(T_Y(p)−1)/p).                         (2)

The recurrence may include artificial repeated labels; they occur only in the enlarged positive sum. The inequality charges each genuinely shared ancestor only once before this enlargement.

## A uniform bound for the tree factors

Write T(p) for the same recurrence with all child primes permitted. First T(p)≤p−1: it holds at p=2, and induction bounds the child factor by 1+q^(α−1)(q−1)≤q. Their product is at most rad(p−1)≤p−1. If T(q)≪q^η is available, for any fixed δ>0 and every sufficiently large q the child factor is at most q^(max(η−(1−α),0)+δ). The finitely many smaller q contribute a fixed bounded product independent of p. Thus the new exponent max(η−(1−α),0)+δ is also valid. Taking δ strictly smaller than 1−α and iterating from η=1 proves T(p)≪_{α,ε}p^ε for every ε>0. Monotonicity of the recurrence gives T_Y≤T.

For β<β'<1−α choose ε with 0<ε<1−α−β'. Expanding the root factor, for constants depending on α,β' only,

    T_Y(p)−1 ≪ Σ_{d|p−1, d>Y} d^(−β').

Indeed each squarefree subset of distinct child primes has product d, and ∏_{q|d} q^(α−1)T(q) ≤ C^ω(d) d^(α−1+ε). The elementary C^ω(d)≪_δ d^δ absorbs the remaining gap to −β'.

For every d≥2 a trivial sum over p=1+jd≤d² gives O(log(2d)/d) for their reciprocal weights. For p>d², Brun–Titchmarsh gives π(z;d,1)≪z/(φ(d)log z) at z≥d². Partial summation therefore gives

    Σ_{p≤H,p≡1 mod d} 1/p ≪ log(2d)/d + log log(3H)/φ(d).

Use φ(d)≫d/log log(3d), sum d^(−β') times this bound over d>Y and take logarithms in (2). Both tails converge, with log E G_{>Y}^α ≪_{α,β,β'}(1+log log(3H))Y^(−β), using β<β'. Deterministically G/G_{>Y}≤∏_{q≤Y}q≤exp(O(Y)), by Chebyshev's bound. Choosing Y=max(2,(log log(3H))^(1/(1+β))) proves (1), enlarging the constant over bounded H. Markov's inequality with fixed α approaching 1 gives the exponent statement. For the conditional consequence take α∈(1/(1+ε),1).

This uses the disjoint cancellation primes of the actual squarefree label. For context, Erdős, Luca and Pomerance study the normal and average size of gcd(n,φ(n)) under uniform integer sampling in On the proportion of numbers coprime to a given integer, https://math.dartmouth.edu/~carlp/PDF/gcdnphin14.pdf, Theorem 11. The independent cutoff law here includes much larger products than a uniform integer cutoff H. The estimate does not show that a near hit must have G above H^(1+ε), or exclude a positive derivative.