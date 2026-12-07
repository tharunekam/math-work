# An inverse logarithm for distinct multiples at every offset

**Theorem.** For every 0<γ<1 there is Cγ such that every interval of

    ceil(Cγ n^(4/3) / (log(2n))^(γ/3))

consecutive integers contains n distinct integers x_d with d|x_d for d=1,...,n. The starting integer is arbitrary. Thus the full family has the upper scale n^(4/3)/(log n)^(1/3−o(1)) in the standard sense of a fixed arbitrarily small loss in the logarithmic exponent. In particular the registered integer-power budget j=3 holds for all sufficiently large n, including the extra endpoint of its open interval. The unrestricted exponent 1+o(1) and the modular expansion predicate at j=3 are separate and remain open here.

This improves the all-period bound proved in UniformFourThirds.md; that earlier bound also applies to independently specified residue classes. The new logarithmic saving uses that the rows consist of genuine multiples. Chen and Korsky, arXiv:2607.26450v2, Theorem 1.1 gave n^(4/3) times a subpower factor for the full family. Their Theorem 1.2 gave the prime-moduli bound n^(4/3)/(log n)^(1/3). Our argument uses their parity-midpoint construction, the actual-fibre and density estimates in our earlier note, and a separate counting estimate for pairs divisible by a common product of small primes.

## 1. Local target and sparse periods

Write D⊆(X/2,X] for m distinct periods and ρ=m/X. Each S_e is a row of L consecutive multiples of e with even L≥4. The union U is contained in an interval of XL slots. All constants below may depend on the fixed γ. We prove that

    |U|≤m   implies   L³ ≪γ X/(log(2X))^γ.                       (1)

Choose γ<θ<a<1. By SparsePeriodSets.md (1), for ρ<(log X)^(−θ) we have L³≪X ρ exp(O(Φ(1/ρ))) where Φ(w)=log w/log log w for large w. Since exp(O(Φ(w)))≤w^ε for any fixed ε>0 and sufficiently large w, this implies (1) for the entire sparse range upon choosing θ(1−ε)>γ. In the remaining case ρ≥(log X)^(−θ). The pure four-thirds estimate permits L≪X^(1/3). If L<X^(3/10), (1) is immediate. Hence assume X^(3/10)≤L≪X^(1/3), with X sufficiently large.

## 2. Typical divisors of an integer and its multiplier

Let Y=exp((log X)^a), let P be the odd primes ≤Y, let λ=Σ_{p∈P}1/p, and let ω(v)=#{p∈P:p|v}, including negative v or v=0 by divisibility. Mertens' reciprocal-prime theorem gives λ=a log log X+O(1). Choose θ/a<κ<1. There are fixed constants η>0 small and T>1 large such that on any interval of M consecutive integers with M≥X^(3/10), the number of integers outside ηλ≤ω≤Tλ is

    O(M exp(−κλ)) + X^o(1).                                      (2)

The o(1) here and below is as X→∞ with a,θ,γ fixed. We give the uniform-in-offset proof. For 0<z<1 choose z small and η small with 1−z+η log z>κ. The identity z^ω=∏_{p|v,p∈P}(1−(1−z)) has an upper Bonferroni truncation at even order J, where J is a sufficiently large fixed multiple of λ rounded to an even integer. In summing over the interval, divisibility by any specified squarefree q has count M/q+O(1). There are ≤(1+Y)^{O(J)}=X^o(1) terms. The normalized independent-product sum is ≤exp(−(1−z)λ), plus truncation error ≤((1−z)λ)^(J+1)/(J+1)!, which is ≤exp(−3λ) by choosing the fixed multiple large. Since 1_{ω<ηλ}≤z^(ω−ηλ), this proves the lower-tail estimate (choose η sufficiently small also to have −η log z<1). The extra factor z^(−ηλ) in the counting error is still X^o(1). For the upper tail set j=floor(λ). The sum of binom(ω,j) is ≤M λ^j/j! + X^o(1). On ω>Tλ it is at least (Tλ−j)^j/j!, so the fraction is O((T−1)^(−j)) up to the stated error. Fix T sufficiently large. The derivation is valid for intervals containing zero.

Discard periods outside these bounds. By (2) applied on the dyadic band, the discarded number is o(m), since exp(−κλ)=o(ρ). Write E for the remaining periods. In each e row its multiplier runs over L consecutive integers. The bound (2) shows that only o(L) of them have more than Tλ small primes. Because ω(ej)≤ω(e)+ω(j), all but o(mL) remaining incidences satisfy ω(u)≤2Tλ. This is where genuine divisibility, rather than independent phases, enters.

## 3. Marked midpoint paths

Use degree deg(u)=#{e∈E:u∈S_e}. For a fixed sufficiently large K let V={u:deg(u)≥L/K}. The complement accounts for at most mL/K incidences since |U|≤m. At each u∈V with ω(u)≤2Tλ, write h=deg(u). All h prime supports {p∈P:p|e} for e through u lie in the support of u and have sizes between ηλ and Tλ. By Cauchy–Schwarz the sum of overlaps over ordered pairs of these rows is at least

    (h ηλ)²/(2Tλ) = (η²/(2T)) λ h².

Since each overlap is at most Tλ, a fixed positive fraction of all pairs have at least cλ shared odd primes, for a fixed c>0. Hence a fixed positive fraction of middle rows e through u have ≥c' h partners d with this overlap, after shrinking constants; the single choice d=e is removed for large L. Summing over sites, there are ≫mL such good middle-row/site incidences. For each choose another endpoint w≠u in the same row with the same index parity, at least L/2−1 choices, and set x=(u+w)/2.

Retain triples (e,u,w) with x,w∈V and with actual pair multiplicity r(u,w)=#{f∈E:u,w∈S_f} at most C₁ A₀, where A₀=m^(−1)Σ_{e∈D}σ₋₁(e). The two low-site roles remove at most 2mL²/K triples, and the true-fibre estimate in UniformFourThirds.md (2) removes at most 33mL²/C₁. The initial good fraction depends only on η,T; choose K and then C₁ sufficiently large so that ≫mL² triples remain. Choosing d among the ≥c' h partners now gives ≫mL³ paths. Put t=ceil(5λ/log λ); eventually t<cλ/2. Each path admits at least binom(floor(cλ),t) choices of q formed by t distinct shared odd primes. Such a q divides d,e,x,w.

For z∈V write M_d(b)=#{z∈V:z≡b mod d}. For a fixed q define

    E_q = Σ_{d∈D, q|d} Σ_{b mod d, q|b} M_d(b)².

A marked path maps to (q,d,x,w), which determines u=2x−w. At most C₁ A₀ middle rows occur in any fibre. We have w≡2x mod d since u is a multiple of d. Multiplication by two maps residue classes divisible by q into themselves and has fibres of size at most two. Cauchy–Schwarz bounds the number of possible endpoint pairs for fixed q,d by √2 Σ_{q|b}M_d(b)². Therefore, for Q_t the t-fold products of distinct primes of P,

    m L³ binom(floor(cλ),t) ≪ A₀ Σ_{q∈Q_t} E_q.                 (3)

Constants in (3) can depend on η,T. All thinning of triples occurs before their multiplicity of marks is used.

## 4. An averaged congruence count with both endpoints divisible by q

For any squarefree q≤Y^t and all sufficiently large X,

    E_q ≪_K X² τ(q)² [ q^(−2) + (log(2L))³/L ].                 (4)

The leading constant is independent of q. All q≤Y^t=X^o(1) satisfy X/q≥4L. For the diagonal, each u∈V is seen by ≥L/K rows, and a row e has at most 1+L gcd(e,q)/q sites divisible by q. The number of d's divisible by q is at most X/q. Since Σ_{e≤X}gcd(e,q)≤XΣ_{h|q}φ(h)/h≤Xτ(q), the diagonal is ≤K X²[1/(qL)+τ(q)/q²].

For the off-diagonal, use the ≥L/K rows through each endpoint independently and then bound the sums over row periods by all e,f in (X/2,X]. Rows added for this upper bound may be any length-L rows in the same block. It suffices before the factor (K/L)² to count quadruples e,f,v∈S_e,u∈S_f with v≠u and q|v,u, weighted by the number of d∈(X/2,X] with q|d and d|v−u. Set k=|v−u|/d≤2L. Fix the sign and k. Divide the original index of u into consecutive boxes of length k, at most 1+L/k boxes. Within one such box, kX/2<±(v−u)≤kX restricts the original index of v to an interval of length O(k), since the range of u is at most kX and e>X/2. Overcount using this rectangle of original row indices. The condition q|v selects an index class modulo q/h, h=gcd(e,q), or the class is empty; likewise q|u selects one modulo q/g, g=gcd(f,q). In compressed coordinates i',j' the side lengths are bounded by

    U₁=C(1+kh/q),   U₂=C(1+kg/q),

and the condition kq|v−u becomes (e/h)i'−(f/g)j'≡s mod k, with an arbitrary translation s. Bounds on intervals below hold uniformly in their starts and lengths. This uniformity is necessary because the rectangles depend on the row offsets and slopes.

For completeness, use character orthogonality modulo k. For a frequency of order l|k and a slope e'=e/h, the interval sum has magnitude ≤min(U₁,1/(2||v e'/l||)), where v is a unit modulo l and the bound at an integer is U₁. Enlarging to all e'≤X/h, a residue modulo l has at most 2X/(hl) representatives since X/h≥4L. Summing the geometric-series bound over residues shows that the sum over these slopes is

    ≪ (X/h)[U₁/l + log(2l)].

Indeed the zero residue contributes U₁ and the remaining reciprocal distances sum to O(l log(2l)). The same bound holds for f' and U₂. For l=1 this just bounds the zero frequency. Taking absolute values eliminates dependence on the translation s. There are φ(l) such frequencies. Thus a box, summed over both slope sets for given h,g, has at most a constant times X²/(hg) multiplied by

    (U₁U₂/k) Σ_{l|k} φ(l)/l²
       + ((U₁+U₂)/k) τ(k) log(2k) + (log(2k))²

solutions. This follows by multiplying the two one-dimensional bounds, summing φ(l), and using the normalizing factor 1/k. The sum in the first term is ≤σ₋₁(k). The second and third terms cost O(τ(k)log(2k)+log²(2k)), since U₁+U₂≪k for k≥1. Dividing U₁U₂/k by hg leaves O(k/q²+1/q+1/k). There are ≤τ(q)² strata h,g. Sum over the 1+L/k boxes, both signs, and k≤2L. We have Σ_{k≤M}σ₋₁(k)≤ζ(2)M and Σ_{k≤M}τ(k)/k≪log²(2M) by reversing divisor sums. The bound before the high-degree factors is

    ≪ X² τ(q)² [ L²/q² + L(log(2L))³ ].

This proves (4). The Fourier argument counts actual choices of divisors since each signed nonzero gap and k determine d uniquely. Enlarging the sign strip and congruence rectangles only increases the upper bound.

## 5. Summing the marks and matching all periods

Here τ(q)²=4^t. If C₂=Σ_{p odd}1/p²<∞, then Σ_{q∈Q_t}1/q²≤C₂^t/t! and |Q_t|≤Y^t=X^o(1). Dividing (4) summed over q by the binomial in (3) gives

    (Σ E_q)/binom(floor(cλ),t) ≪ X² [ (C₃/λ)^t + X^(−3/10+o(1)) ]
                                ≪ X² exp(−4λ).

In the second estimate, t=ceil(5λ/log λ), all constants are fixed and L≥X^(3/10). Also binom(floor(cλ),t)≥(cλ/3)^t/t! for large λ. The bound A₀≪1+log(1/ρ) follows from Σ_{b≤X}b^(−1)min(m,X/b) as in SparsePeriodSets.md. In the dense case ρ^(−1)≤(log X)^θ=O(exp((θ/a)λ)). Consequently (3) gives

    L³ ≪ X ρ^(−1) (1+log(1/ρ)) exp(−4λ) ≪ X/(log X)^γ.

Together with the sparse case this proves (1).

For each dyadic X≤2n take a separate interval of XL consecutive slots, with even L greater than the cube root of the bound in (1) for that band. Every period e≤X has L consecutive multiples in these slots. A Hall-deficient nonempty subfamily would contradict (1). The representatives selected in disjoint blocks are distinct across all bands. The dyadic sum of X^(4/3)/(log(2X))^(γ/3) is Oγ(n^(4/3)/(log(2n))^(γ/3)), by splitting at √n and summing the two geometric tails. This proves the theorem for every shift. Taking any γ>0 yields width o(n^(4/3)). Adding one to pass to an open interval leaves its cube at most n^4 eventually, the j=3 integer-power assertion. No symmetry of a randomly selected start or assumption on the prime factors of the offset is used.

Verification status: written argument with independent checks of the marked-path charging, the uniform average over slopes, the sparse/dense transition and the uniform divisor tails. The finite checker accompanying this note tests intermediate exact counting identities. A full native Lean or official registry verdict for this asymptotic estimate has not been obtained. The actual stock verdict on the preceding modular reduction is a different result.

Sources: Kaizhe Chen and Samuel Korsky, Improved Bounds for Distinct Multiples in Intervals, https://arxiv.org/abs/2607.26450v2 (midpoint method and benchmark). Mertens' second theorem supplies the standard reciprocal-prime asymptotic, https://mathworld.wolfram.com/MertensSecondTheorem.html.
