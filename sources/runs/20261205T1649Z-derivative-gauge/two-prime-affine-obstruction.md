# No one-sided second-order expansion at any interior point

Let F denote the limiting CDF of φ(n)/n and put β₀=6600/3481 (approximately 1.89601). For every x in (0,1), every real L and every β>β₀, on each side separately one has

    limsup |F(x+t)−F(x)−Lt|/|t|^β = +∞   as t→0 from that side.            (1)

In particular F has no finite one-sided Taylor expansion through degree two anywhere in the interior. A finite positive first derivative, if present, has an o(|t|) error. Formula (1) describes how slowly that error must vanish at least along some sequences. The existence of the derivative remains open.

## Two primes per approximation step

Write r for a squarefree prefix ratio above x, g=r−x, and q=r/g. Begin with q sufficiently large and at least the next unused prime. Such a seed exists by multiplying consecutive factors (1−1/p) over primes above a fixed threshold until the next multiplication would give a ratio at or below x. The selected finite prefix stays strictly above x and the threshold can be arbitrarily large, as in the [short-interval lower bound](every-window-lower-bound.md).

Use θ=21/40, U=q^θ, A=2−θ=59/40 and Y=q^A. The Baker–Harman–Pintz lower bound gives ≫U/log q primes p in [q+U,q+3U] for all large real q. In fact their final displayed estimate bounds the number in [z,z+z^(21/40)] below by a positive constant times z^(21/40)/log z. Apply it at z=q+U. [Baker, Harman and Pintz, *The difference between consecutive primes, II*, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

After selecting p the prefix remains above x and its new parameter is

    q'(p)=q(p−1)/(p−q) = q + q(q−1)/(p−q).

The values q' lie between fixed positive multiples of Y. Distinct p give values separated by ≫Y/U, since the absolute derivative of the displayed function on this band is ≍q²/U². Put δ=θ/A=21/59, so U=Y^δ.

Stadlmann gives Σ_(p_n≤T)(p_(n+1)−p_n)² ≪_ε T^(123/100+ε). Consider the closed consecutive-prime gaps of length at least Y^γ which intersect the range of q'. Their left endpoints are O(Y), including the gap which contains the lower endpoint of the range. The total number of candidate q' in the union is at most

    O_ε(Y^(123/100+ε−2γ) + (U/Y)Y^(123/100+ε−γ)).

Indeed a gap of length d contains O(1+dU/Y) candidates, and the two sums are bounded by the second moment. For any γ>(123/100−δ)/2 sufficiently close to that threshold, both displayed exponents are below δ with a strict margin, since γ>23/100 as well. Choose ε accordingly. The total is o(U/log q). One of the allowed q' therefore lies outside all the long closed gaps. There is a strictly larger prime p₊ and a strictly smaller prime p₋ within Y^γ of it, even if q' is itself prime. Both p₊ and p₋ exceed the first selected p since Y/q→∞. [Stadlmann, *On the mean square gap between primes*, Theorem 1](https://arxiv.org/pdf/2212.10867)

Selecting p₊ keeps the new ratio r₊ above x, while selecting p₋ gives r₋<x. Each of the endpoint ratios satisfies

    r_±/|r_±−x| = q'(p_±−1)/|p_±−q'| ≫ Y^(2−γ).

Both are positive and bounded away from zero for large q, because they approach the interior x. The product of the two new primes costs at most C q^(1+A). The upper branch is eligible for repeating the construction since its new parameter greatly exceeds p₊. The two strict inequalities mean that the constructed ratios differ from x even when x is attainable by some other prime pattern.

## Size of the approximating denominator

Iterate on the upper branch. At each step keep the lower endpoint too as an approximation from the other side. For the upper path, if m is its current squarefree product and a new endpoint has product m' and parameter Q=r'/|r'−x|, the estimates give

    m' ≤ C m q^σ,     Q ≥ c q^ρ,     σ=1+A,     ρ=A(2−γ)>1.

Take any d>σ/(ρ−1). At sufficiently large q, Cq^(d+σ)≤c^d q^(ρd). Induction, with a fixed factor to absorb the initial m, proves m'≪_x Q^d on the upper path and its lower siblings. The upper parameters grow to infinity and so do those of the lower siblings. Let γ decrease to its permitted threshold. Since Aδ=θ=2−A,

    inf σ/(ρ−1) = 2(1+1/A)/(3−123/100) = 6600/3481.

Thus for every d>β₀ each x has infinitely many squarefree approximants from each side with m≪_(x,d) Q^d. For an alternate calculation, the easier inputs θ=4/7 from the short-interval PNT, the Peck–Maynard second moment 5/4+ε, and γ=3/7 yield d>119/61<2. In that case the margin for the number of large gaps is 2/5−11/28=1/140. [Maynard's account of Peck's bound](https://arxiv.org/abs/1201.1787)

## Concentration at the approximants

Fix β>d>β₀ and choose an integer M>β+2. For each of the approximants write r_m=φ(m)/m, Q=r_m/|r_m−x| and w=Q^(−M). All selected primes are at most m≪Q^d. Prescribe their exact pattern up to Q^(2M), which exceeds m. Mertens gives the pattern probability ≫1/[φ(m)log Q]≫ Q^(−d)/log Q. Independently the expected remaining loss is O(Q^(−2M)) by summing reciprocal squares. Markov puts at least half of the prescribed mass in [r_m−w,r_m] for large Q.

For either chosen side, the interval endpoints are on that side and at distance comparable to 1/Q from x since w=o(1/Q). If a one-sided O(|t|^β) affine approximation held at x, subtracting its two endpoint estimates would bound the mass by O(w+Q^(−β))=O(Q^(−β)). The continuity of the totient CDF permits either endpoint convention. Since β>d, this contradicts the lower bound at an unbounded sequence of Q. This proves (1). No conditional prime-gap hypothesis is used.

This is a paper proof. No claim of literature priority or full prize solution is made.
