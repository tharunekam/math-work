# Large congruences are negligible after conditioning at a point of finite upper density

Consider the ordinary independent Euler product X=∏_p(1−1/p)^{B_p}, Pr(B_p=1)=1/p. Fix x∈(0,1) satisfying Pr(|X−x|≤r)≤A r for all sufficiently small r>0. For H→∞ let m=∏_{p≤H:B_p=1}p and let c/d=φ(m)/m in lowest terms. Fix C,σ,δ>0. Write W for either |X−x|≤C/H or |c/d−x|≤C/H.

Except for a subset of W of probability O(H^(−1−η)) for some η>0, all the following hold simultaneously for every selected p with H^(1/2+σ)≤p≤H:

* gcd(p−1,m/p)<H^δ.
* gcd(p−1,r−1)<H^δ for every other selected prime r≤H.
* p divides the reduced denominator d. All but a factor <H^δ of p−1 divides the reduced numerator c, in the precise sense (p−1)/gcd(p−1,c)<H^δ.

The exception for the divisibility p|d uses a modulus lower threshold smaller than H^(1/2+σ), which one can arrange by replacing δ by a smaller positive number. There is no assumption on the remaining marks. In particular every finite ordinary derivative centre satisfies the upper-density hypothesis. At a finite positive derivative the exceptional conditional probability for the full-law window tends to zero with a power saving.

## A residual-dependent congruence estimate

Put L=ceil(3 log H/log log H). The event ω(m)>L has probability H^(−3+o(1)) by the elementary factorial-moment bound in e0380adb8586e022118228a1512858f71482f098. Consider a dyad Q≤p<2Q with Q≤H, and any set of at most H^o(1) congruence classes a_i modulo M_i≥H^δ assigned to each squarefree residual label z through H with ω(z)≤L. The H^o(1) bound is uniform over the residuals and dyads. For the full-law window the assignments may also depend measurably on the independent tail above H. Then

    H Pr(W, ω(m)≤L, some selected p in the dyad
          belongs to one of the classes for z=m/p)
       ≪ H^o(1)(H/Q² + H^(−δ)).

To prove this, sum over p and unselected-at-p residual states z. The exact weight ratio is Pr_H(m=pz)/Pr_H(m=z)=1/(p−1); the tail is independent and unchanged. Let R denote φ(z)/z for the prefix window, or φ(z)/z times the actual tail above H for the full window. For each fixed residual data, the parent window is |R(1−1/p)−x|≤C/H. If it can hold anywhere on [Q,2Q], R≥x/2 for large H and |R−x|≤D/Q with D fixed. The eligible real p occupy an interval of length O_{x,C}(Q²/H) by differentiation. Consequently a single indicated residue class contributes at most O(1+Q²/(H M_i)) possibilities, before even testing primality.

For the full window the residual reference distribution (with the restriction p∤z dropped after the positive sum) gives Pr(|R−x|≤D/Q)≤A D/Q. For the prefix window this probability is also O(1/Q): given the prefix there is probability at least 1/2 that the subsequent drop is ≤4/Q, by the tail expectation ∑_{l>H}l^(−2)≪1/H and Q≤H. The full product then belongs to the enlarged window (D+4)/Q. Multiplying by the weight ratio O(1/Q), the number of possibilities and H proves the estimate. For Q≥H^(1/2+σ)/2 both terms have a fixed power saving. There are O(log H) dyads.

For the first assertion take the classes 1 modulo each divisor M≥H^δ of z. Their number is at most 2^L=H^o(1). For the second take 1 modulo every divisor M≥H^δ of each r−1 with r|z prime. There are ≤L·max_{n≤H}τ(n)=H^o(1) such choices by the divisor bound. If a selected p in the high range cancelled from d, some selected r>p would have p|r−1, violating the first conclusion for r with a suitably small threshold. Finally write G=gcd(m,φ(m)), so c=φ(m)/G. For A0=p−1|φ(m), elementary prime valuations give A0/gcd(A0,c) dividing gcd(A0,G), which divides gcd(p−1,m/p). This proves the numerator statement.

## Rational centers and successive deletions

For the prefix window at a nonattained rational x=a/b, h=gcd(c,q−1) and t=d/q with q=P⁺(m) satisfy h≤(a+bC)t, by h|at+(bc−ad)≠0. The theorem therefore forces t≫q/H^δ and d≫q²/H^δ at q≥H^(1/2+σ), away from power-negligible normalized mass. A marked annulus at distance ≍1/H with some prime p≥H^u has |bc−ad|≫H^(2u−1−δ) for fixed u>1/2. For u=30/43 the limiting exponent here is 17/43. This sharper exponent uses the upper-density hypothesis; the unconditional rational result in the square-root note gives 2/43 at the same u.

For any fixed k the variable-cutoff deletion bound in 5ed954aeb537e495ba3b07f6321e0ae011d5637e transfers this one-prime estimate down the largest k selected primes q₁>⋯>q_k≥H^(1/2+σ). The cutoff at the jth step is at most 2H, so the next prime exceeds its (1/2+σ/2) power. Thus, in the prefix window outside a power-negligible exceptional set, each successive numerator gcd h_j exceeds q_j/H^δ. At a nonattained rational the exact denominator recurrence of that note gives d≫q_k(∏_{j≤k}q_j)/H^(kδ). These implications do not establish the upper-density hypothesis at either 3/4 or 5/8.
