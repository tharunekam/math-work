# Extremal interval profiles and a finite spatial bound for shifted six-term counts

Worker w34, Erdős 241. All intervals of integers are normalized by N, so that a label a has coordinate a/N. Write E6(t) for the ordered count with three positive and three negative labels, and E42(t) for the one with four positive and two negative labels. All six coordinates may repeat. These estimates constrain correlations of the original integer sets. The coefficient-one asymptotic for their size is still open.

## Finite theorem

Let A be a nonempty B3 subset of [1,N], with N positive and m=|A|. Let μ put mass 1/m at each normalized label and let e=W1(μ,U), where U is uniform probability on [0,1]. For every nonzero integer t and, respectively, for every integer t,

    E6(t)  ≤ (5/3 + 9e) m³ + 18m²,
    E42(t) ≤ (5/3 + 9e) m³ + 28m².                                  (1)

In particular all shifts have limiting coefficient at most 5/3 along any sequence with m tending to infinity whose normalized labels converge to the uniform distribution. The estimate is meaningful without a hypothesis on m³/N. Conversely a fixed excess over 5/3 in either normalized count forces a positive Wasserstein distance even after optimizing the shift.

For a probability ν on [0,1], let Q be its increasing quantile on (0,1) and put

    Tν(p) = ∫_(1−p)^1 Q(u) du − ∫_0^p Q(u) du,       0≤p≤1.

This is the greatest difference of first moments of two submeasures of ν of mass p. For an empirical measure one fills from the appropriate endpoint and splits the mass of the last atom if needed. The integral formula also shows Tν(p)=Tν(1−p). For U it is p(1−p). For p≤1/2 its two integration intervals have disjoint interiors. For p>1/2 use the symmetry. Therefore

    |Tμ(p)−p(1−p)| ≤ ∫_0^1 |Qμ(u)−u| du = e.                        (2)

Let R4(d) count ordered representations of d=a+b−c−d'. When d is outside A−A its first positive and first negative marginals α and β are at most two, with common sum R4. The checked first-moment identity is d R4 = 2 Σ_a a(α(a)−β(a)). At p=R4/(2m), the two submeasures with weights α/(2m), β/(2m) are dominated by μ, both of mass p. Thus for r=|d|/N,

    r p ≤ 2 Tμ(p).                                                    (3)

This also holds if p=0. The existing diameter bound amounts to Tμ(p)≤1−p. The quantile bound uses both location and multiplicity.

There is also a finite dual proof of the same improvement without sorting atoms. For weights f,g∈[0,1] of equal μ-mass p, and any lower and upper cutoffs L,U, their signed first moment is at most (U−L)p+∫[(x−U)_++(L−x)_+]dμ. Apply this in both orientations. Put L=p, U=1−p. The sum of the two positive parts is 1-Lipschitz even when the cutoffs cross, and its uniform integral is p². Its μ-integral is at most p²+e by coupling. Thus Tμ(p)≤p(1−p)+e. This dual description can be evaluated directly from finite labels.

Write K(r)=(1−|r|/2)_+. By (2) and (3), p(p−1+r/2)≤e. In particular p≤K(r)+√e: if p>K(r), then (p−K(r))²≤e. If K(r)>0 we also have p≤K(r)+e/K(r). For r>2 the count vanishes anyway. Sum these inequalities over ordered pairs of A using R4(t+b−a) and R4(t−a−b), respectively. Outside the good residuals, the previously proved exceptional contributions are at most 18m² for E6 and 28m² for E42. For E6 use t≠0. For E42 the bound also holds at t=0. Adding all the nonnegative pair bounds covers the good pairs.

Couple two independent μ-labels coordinate by coordinate with independent U-labels at expected distance e each. Since K has Lipschitz constant 1/2, replacement costs at most e in its pair average. For either pair statistic the uniform average is H(s)=E K(X−Y−s), X,Y independent uniform. Here s=t/N in the difference case and s=t/N−1 in the sum case, by reflection of one uniform label. The triangular density of X−Y and K are both even and decreasing on the positive axis. Their convolution has the same property, for example by taking mixtures of indicators of symmetric intervals. In particular H(0)=5/6. For |s|≤1 there is no truncation and direct integration gives

    H(0)−H(s) = s²/2−|s|³/6.

If |s|≤3/7, every original pair has residual r≤1+3/7, hence K(r)≥2/7 and p≤K(r)+7e/2. The normalized full good-pair upper bound is 2[5/6+e+7e/2]. If |s|≥3/7, use p≤K(r)+√e. The uniform average now loses at least H(0)−H(3/7)=27/343≥1/14. Since √e−7e/2≤1/14 by completing the square, the same bound follows. This proves (1).

## Correlations in a globally extremizing sequence

Let Λ=limsup_N f(N,3)³/N. The elementary signed packing bound gives finiteness and the already proved Bose–Chowla lower bound gives positivity. Suppose N_j→∞, A_j⊆[1,N_j] are B3, m_j³/N_j→Λ, and their empirical probabilities converge to μ. Then for every interval J⊆[0,1],

    μ(J)³ ≤ |J|.                                                      (4)

Indeed, restrict to a slightly enlarged open interval, translate its integer points to [1,L_j], L_j/N_j tending to the enlarged length, and use the definition of the limsup on f(L_j,3)³/L_j. Portmanteau for open sets bounds their limiting mass, and shrinking the enlargement proves (4), including degenerate intervals. In particular μ has no atoms. The same argument for a fixed arithmetic progression of step q divides the right side of (4) by q for the subprobability in any single residue, because affine pullback preserves B3.

The quantile of μ therefore satisfies Q(v)−Q(u)≥(v−u)³ for 0<u<v<1. For independent μ-labels X,Y, the quantile identity for the Gini mean difference yields

    E|X−Y| = 2 ∫_(1/2)^1 (2p−1)[Q(p)−Q(1−p)] dp ≥ 1/5.              (5)

The Gini constant is sharp under (4) alone. The quantile Q(p)=[1+(2p−1)³]/2 has the required separation: at fixed v−u, its increment is smallest for u+v=1, where it equals (v−u)³. It gives equality in (5). This is a probability-measure example and does not assert a B3 realization.

The kernel L(x)=2/(2+|x|) is positive definite on the line: it is the nonnegative mixture ∫_0^∞ 2 exp(−2t) exp(−t|x|) dt. For any probability μ, the average of L against a translate of μ*μ or μ*μ̃ is at most its unshifted μ*μ̃ average. One can apply Cauchy–Schwarz to its nonnegative Fourier representation; the absolute value of each shifted characteristic factor is |μ̂|². On the support of X−Y we have L(x)≤1−|x|/3. Thus (5) bounds the latter average by 14/15. The finite off-difference bound gives p≤L(r); the same exceptional counts as in (1) apply. Passing to the limit in the unshifted pair average of this bounded continuous kernel, independently of how the integer shifts vary, gives

    limsup_j sup_(t≠0) E6(A_j,t)/m_j³  ≤ 28/15,
    limsup_j sup_t E42(A_j,t)/m_j³    ≤ 28/15.                       (6)

The earlier L²-density estimate is stronger when Λ≥2. Here extremality yields (6) throughout the possible range of Λ. More generally a sequence of positive limiting density λ≤Λ gives μ(J)³≤(Λ/λ)|J| and the same calculation yields 2−2λ/(15Λ) as the coefficient. The finite inequality (1) applies independently of global extremality and can improve these universal coefficients when the spatial profile is close to uniform.
