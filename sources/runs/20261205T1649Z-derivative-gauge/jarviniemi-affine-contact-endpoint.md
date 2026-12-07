# Bilateral affine remainders at the endpoint 20/11

Let F be the limiting Euler-ratio CDF, 0<x<1 and L real. Write θ=9/20, b=31/20, α=20/11, and c*=2α/log b. With H=1/h and log_k denoting k repeated natural logarithms, for each sign s∈{−1,1} and every c<c*,

limsup_{h↓0} |F(x+s h)−F(x)−s Lh| / [h^α exp(c log_2 H log_3 H)] = ∞.

This applies in particular at the endpoint exponent with any fixed power of log(1/h) in the denominator. The gauge is o(h). The existence of a finite positive first derivative remains open.

## Shrinking prime-rich bands

Put u(q)=q^θ/(log_2 q)^2. Call q regular if both bands q+[10u(q),30u(q)] and q−[10u(q),30u(q)] contain at least ε u(q)/log q primes, for a small absolute ε>0. Järviniemi's Lemma 3.1, with its hypothesis proved in the paper for c=0.45, bounds the measure of y∈[X,2X] for which (y,y(1+δ₀)] contains fewer than d yδ₀/log X primes by O_ν(X^(0.18+ν+θ)). Here d>0 is fixed and δ₀=X^(θ−1)/(log_2 X)^2 is the paper's actual test scale. [Järviniemi, parameter definitions in §1.2, Lemma 3.1, the paragraph preceding Theorem 3.2, §§7–8](https://arxiv.org/pdf/2212.10965).

For centers z on scale X, every deficient band contains a subinterval of starts y of length ≫u(X) for which that entire native test window lies inside the band and is deficient. Indeed yδ₀≤2u(X) for y∈[X,2X], and the band has length 20u(z)≫2u(X). The comparison holds using the dyadic block containing y, also if the band crosses a dyadic endpoint, since u(z)/u(y)→1 when |z−y|≤30u(z). Take ε sufficiently small relative to d. Pairwise disjoint bands thus yield at most O_ν(X^(0.18+ν)(log_2 X)^2) deficient centers per sign, after splitting into a bounded number of dyadic blocks. The candidate centers below have spacing much greater than u(X), so bands for each sign are disjoint.

## Regular iteration and denominator

Use the Baker–Harman–Pintz seed in prime-rich-affine-contact.md. Its candidates on scale Y have count Y^(21/59+o(1)) and spacing ≫Y^(38/59), so some large seed q is regular at the new, smaller band scale. For r=φ(m)/m>x and q=r/(r−x), a right-band prime p creates r'=r(1−1/p)>x and q'=r'/(r'−x)=q+q(q−1)/(p−q). The successor scale is Y=q^b(log_2 q)^2. Integer prime spacing gives separation ≫q^(2−2θ)(log_2 q)^4=Y^(22/31+o(1)), and the prime count is ≥Y^(9/31+o(1)). As 22/31>θ and 9/31>0.18, the preceding estimate guarantees a regular successor. A prime from the left band yields an approximant below x with absolute inverse gap Q=r'/|r'−x| on the same scale Y. Successive primes are distinct and exceed the old factors by taking the original seed sufficiently far along.

Let Λ_j=log q_j. Along the growing upper chain,

Λ_(j+1) = b Λ_j + 2 log(log Λ_j) + O(1),
log m_(j+1) = log m_j + Λ_j + o(1).

The first recurrence gives Λ_j≍b^j: for large seed it grows between b^j and (b+1)^j up to constants, making the accumulated additive errors after dividing by b^j summable. Hence log Λ_j=j log b+O(1). Since α(b−1)=1, D_j=αΛ_j−log m_j satisfies

D_(j+1)−D_j = 2α log j + O(1),
D_j = (2α/log b) log_2 q_j log_3 q_j + O(log_2 q_j).

The same estimate holds for each lower sibling, replacing the final upper prime by its lower counterpart: the two final log inverse gaps differ by O(1), while the log denominators differ by o(1).

## Local mass

Along either sequence, the reduced-ratio label r is at distance ≍1/Q from x, where its integer mask denominator m satisfies the preceding estimate. Prescribe precisely the prime divisors of m among primes through Q^(2M) for fixed M>α+2. Independence and Mertens' theorem give probability ≫1/(m log Q), because the selected odds are 1/(p−1)≥1/p. The residual expected decrease of the ratio is O(Q^(−2M)); Markov gives probability ≥1/2 that the decrease is at most Q^(−M). The interval [r−Q^(−M),r] is on the chosen side of x and carries mass ≫Q^(−α) exp(c* log_2 Q log_3 Q−O(log_2 Q)).

If the asserted quotient were bounded on that side, evaluating the affine approximation at both ends would bound this mass by O(Q^(−M)+Q^(−α)exp(c log_2 Q log_3 Q)). This contradicts c<c*. The constants implicit in replacing H by a fixed multiple of Q affect the final inequality by a bounded factor.
