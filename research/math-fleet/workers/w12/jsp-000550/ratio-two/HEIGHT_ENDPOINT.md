# An effective archimedean endpoint for the coefficient-two equation

For F(X)=X(X²−1)(X²−4), the established **unconditional rank four** of the quotient genus-two Jacobian J/Q gives an effective upper bound, in principle, on positive integer solutions of F(y)=2F(x), x≥3 and y>x. This step requires neither an upper rank for either elliptic cover nor a decision on the strict class component. It uses archimedean integrality at the real pole with slope a=2^(1/5). A numerical value for the resulting bound, and an enumeration to that bound, have not yet been produced. No classification of the original solutions follows from the present packet.

## Fixed target, signed short logarithm and naive height

Take P=(t,z) on the quotient, a=2^(1/5)>0, P_a=(a,5(a³−2)), and D_a=[P_a−O+]. The chosen sign follows from the center equation; it is the negative real sheet near a. F(2x)−2F(x)=30x³(x²−1)>0 and F is strictly increasing for x≥3, so 1<t=y/x<2. The divided equation gives the exact identities

    t⁵−2 = 5(t³−2)/x² −4(t−2)/x⁴,
    z = 5(t³−2) −8(t−2)/x².

Thus |t−a|<7/x² by the mean-value theorem. For x≥100 the whole interval between a and t lies in [1,1.2]. There |D′|<1000, while D(a)=25(a³−2)²>4 since a³<1.6. Therefore D>1 on the interval. The second identity ensures z<0 for x≥100, since the difference from 5(a³−2) is at most 5·12·7/x²+8/x². In the real tangent coordinates dual to dt/z, t dt/z let v be the short Abel logarithm from P_a to P. Then |v₁|<7/x², |v₂|<14/x², and **v₁ is nonzero**: t is rational, a is not, and dt/z has fixed strict sign on the interval.

For D_P=[P−O+] represent the degree-zero class using the pair (P,O−). The standard genus-two Kummer coordinates are

    κ(D_P)=(0:1:t:32t²+18t³+6z).

Indeed the fourth affine coordinate before taking the limit at O− is (F₀(t,s)−2zv)/(t−s)². Divide the whole tuple by s; here v/s³→−3, and the highest s-term of F₀ has coefficient 32t²+18t³. Multiplying the resulting projective vector by x³ gives the integer tuple

    (0, x³, x²y, 32xy²+48y³−60x³−48y+96x).

Consequently hκ(D_P)≤3 log x+log 600, without a coprimality condition. The projective Kummer conventions and quartic duplication map are given in Müller, *Explicit Kummer surface formulas for arbitrary characteristic*, §2. [Primary article](https://doi.org/10.1112/S1461157008000156)

## Removing the unknown index with a bounded integer multiplier

Write H=<G1,...,G4>. Its rank is the full rational rank. Use the positive-semidefinite quadratic height hhat on J for the Kummer embedding, with kernel the torsion and hhat(2Q)=4hhat(Q). A uniform, computable two-sided C with |hhat−hκ|≤C follows directly by homogenized duplication. Choose homogeneous integral quartics δ_i for duplication on the Kummer quartic V. The archimedean coefficient norms bound hκ(2Q) from above by 4hκ(Q)+c₊. Since the δ_i have no common projective zero on V, rational polynomial arithmetic gives identities

    N X_j^r = Σ_i A_ji δ_i + B_j V,       N a positive integer,

with homogeneous polynomials and integral coefficients, for each j and common r,N. They follow from the projective Nullstellensatz, and may be found by degree-increasing rational linear systems. For primitive integral coordinates, at each finite prime some X_j is a unit, so gcd_i(δ_i(X)) divides N. At infinity use j with |X_j| maximal and the coefficient sums of the A_ji to obtain a lower bound on max |δ_i(X)|. This yields hκ(2Q)≥4hκ(Q)−c₋ with explicit inputs. Summing the telescoping geometric series permits C=max(c₊,c₋)/3. Heights and the Gram matrix of the four known points can be enclosed to arbitrary prescribed accuracy by doubling. The positive least eigenvalue has a positive rational lower bound found by refinement. Müller–Stoll provide specialized faster genus-two algorithms. [Canonical heights, §§2–3](https://www.mathe2.uni-bayreuth.de/stoll/papers/g2heights-revision2.pdf)

Every coset of H in J(Q) has a rational representative B with hhat(B)≤U=(Σ_i sqrt(hhat(G_i))/2)². In the real Mordell–Weil vector space round the four coordinates to their nearest integers; the Néron–Tate triangle inequality proves the bound. Any torsion is harmless. Thus hκ(B)≤U+C. There are at most (2 ceil(exp(U+C))+1)^4 integral projective tuples of this height and at most two points over each Kummer tuple. Taking outward upper bounds gives a computable integer S with

    [J(Q):H] ≤ S = 2(2 ceil(exp(U+C))+1)^4.

One may enlarge a rounding bound without deciding transcendental equalities. In particular, for every D_P there is an integer 1≤s≤S such that sD_P=Σ_i n_i G_i. No saturation at any further prime, list of representatives, torsion structure, or factorial multiple is required. If λ>0 is a certified lower bound on the least eigenvalue of the Néron–Tate Gram matrix, then

    ||n||₂ ≤ s sqrt((3 log x + log 600+C)/λ).

## A single fixed product and the coefficient-dependent hyperplane

Choose real logarithms u_i of 2G_i, and u_a of 2D_a. These doublings lie in the identity component of J(R), since the component group of the real points of an abelian variety is killed by two (equivalently, lift a real point to a complex log; the sum of that log and its conjugate is real and exponentiates to twice the point). Let ω₁,ω₂ be a basis of its real period lattice, which has rank two. Then for some integers m₁,m₂,

    2s v = Σ_i n_i u_i − s u_a + m₁ ω₁ + m₂ ω₂.

Inverting the fixed real 2×2 period matrix bounds |m_j|; the short vector v, ||n|| bound above and s≤S give

    B = max(1,s,|n_i|,|m_j|) ≤ B₀ sqrt(1+log x)

for an effectively determinable fixed B₀≥1. Archimedean logarithms of these fixed divisor classes and periods may be obtained by Abel integrals on paths avoiding the six algebraic branch points. Complex periods would equivalently use four period vectors and J⁹; no real-logarithm convention is indispensable.

Set G=J⁷, dimension 14, in the product tangent basis induced by (dt/z,t dt/z). The fixed log vector u=(u₁,...,u₄,u_a,ω₁,ω₂) has algebraic exponential (2G₁,...,2G₄,2D_a,0,0) defined over Q(a) of degree five; a has absolute logarithmic height (log 2)/5. The hyperplane W cuts out the first-coordinate linear form with integer coefficients (n₁,...,n₄,−s,m₁,m₂), zeros in all second coordinates. Its logarithmic projective coefficient height is at most log B, up to a fixed basis convention constant if a different metric is chosen. In the displayed orthonormal coordinates its dual norm is at least one. The value of the form is 2s v₁≠0. Gaudron's Theorem 2 (Invent. Math. 162, 2005, pp. 138–139) yields

    log |2s v₁| ≥ −C₂ max(1,log B).

Indeed the absolute value is the distance to W times the dual norm. The theorem for a fixed log vector does not require the algebraic point to avoid proper algebraic subgroups, so in particular the two period factors are allowed. The parameter in the short statement controls the degree of a field defining the hyperplane (here Q suffices); degree five is a valid uniform choice for all algebraic data. The much stronger nondegeneracy condition in a different theorem of the author's 2006 paper must not be substituted. [Primary 2005 theorem, DOI 10.1007/s00222-005-0440-5](https://lmbp.uca.fr/~gaudron/art4.pdf)

For precision about effectivity: the 2005 theorem does not print a numerical C₂ for this group. The discussion on pp. 145–146 lists the embedding-growth constants at all embeddings, local defining equations and addition/differentiation constants, the lower bound on distance from a period to a subgroup tangent space (Proposition 2), field height, and linear-system constant. On p. 153 the author calls the embedding constants theoretically effective. The powers of J and all algebraic points and periods in this application are fixed, independently of x, s, and W. An implementation must actually bound those quantities in a chosen embedding or supply another certified uniform linear-form bound; merely using an unspecified decimal value for C₂ would not yield a numerical cutoff.

## The finite endpoint

Let X=log x and A=log(14S)+C₂(1+log B₀), enlarged if required for the fixed height convention. Comparing the upper and lower bounds gives 2X≤A+(C₂/2)log(1+X). Since log(1+X)≤2 sqrt X, one may take the deliberately loose but finite bound

    X ≤ ((C₂+sqrt(C₂²+8A))/4)²,      x≥100.

This derivation applies to all positive integer points on F(y)=2F(x), even those outside the 216 class. Given numerical S, B₀ and C₂, rigorous lattice reduction on these same seven fixed logarithms can tighten the bound. One can then use the earlier complete rational-direction enumeration to the resulting denominator cutoff. At present the effective-height argument supplies a termination criterion and explicit missing analytic constants. No bound small enough for an executed enumeration has been certified. No conclusion about all interval lengths follows from this particular genus-two argument.
