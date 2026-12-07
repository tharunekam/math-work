# Small two-prime defects removed by higher marked blocks

Fix an interior real x of bounded upper symmetric Euler-ratio density. For positive squarefree m take T_m=1/(φ(m)/m−x), e_m=m/T_m and the original moment V_j(m) of sharp-unrestricted-core-gauge-and-marked-pairs.md, j≥0 fixed. Mark k≥3 distinct divisors p₁<...<p_k=P prime, allowing larger and intervening unmarked prime factors. Assume the original eligibility P⁺(m)≤T_m. At T_m≥P³ any pair of marked primes comparable with P has bounded two-prime defect, of order P³/T_m. The following results hold throughout the indicated portions of this scale. All subtotals include full marked multiplicity and the original time horizon T_m≤X.

## Rational proportions at any fixed rank

Fix k≥3, c>0, C>0, 0≤θ<1 and
     
    η > (k−3)θ + max(0,2θ−1) + max(0,3θ−1).

The full V_j-weight times the number of marked k-subsets is o(S_j(X)) if S_j(X) diverges, on

    P³≤T_m≤P^(k+1−η),         |p_i−ρ_iP|≤C P^θ.

Here c≤ρ_i≤1 are rational with ρ_k=1. They can vary over all lists with reduced numerator and denominator ≤H(P), where H(P)=P^o(1) is any specified common height bound. A k-subset satisfying more than one list need only be counted once. The same bounds hold for U. At rank three, three factors in an interval of width O(sqrt P) are covered through P^(7/2−ε) for each fixed ε>0. An interval of width O(P^(1/3)) reaches P^(4−ε). At fixed rank k, the sqrt(P) interval reaches P^(k/2+2−ε). The examples are statements about the indicated intervals starting at P³.

Put d=∏p_i, f=φ(d), B=m/d, q=1+xT_B, y=d/(d−f), Q_m=1+xT_m and d₀=d−q(d−f). Multiplicativity gives exactly

    q=y Q_m/(Q_m+y−1),       d₀=d(y−1)/(Q_m+y−1)=e_m/e_B>0,
    1/q−1/y=d₀/(q d),        T_m/T_B=d/d₀.

For comparable factors at T_m≥P³, y,q,T_B are comparable with P. Thus d₀ is comparable with P^(k+1)/T_m, in particular d₀≪P^(k−2) and d₀≫P^η in our range. The same inverse formula for a chosen pair gives its stated defect scale. By the cylinder inequality log T_B≪_x log B and T_m>T_B, the true moment obeys V_j(m)≪V_j(B)/d₀. Furthermore P⁺(B)≤P⁺(m)≤T_m≤P^(k+1), so P⁺(B)≤T_B^(k+2) for large q. The sharp polynomial-cutoff comparison in the companion paper sums any uniform o(V_j(B)) row over all these cores through the unchanged horizon X. At bounded q the marked primes, terminal time and full eligible prime support are bounded.

### Intercept and reciprocal expansion

Write β_i=1/ρ_i. Choose positive integers b_i proportional to β_i², and define

    N=Σ b_i p_i,      z=N/(Σ b_iρ_i),      w_i=p_i−ρ_i z.
    Σ β_i²w_i=0.

The positive weighted mean defining z gives z=P+O(P^θ) and |w_i|≪L=q^θ. Put C₁=Σβ_i, C₂=Σ_(i<j)β_iβ_j and C₃=Σ_(i<j<h)β_iβ_jβ_h. Expanding 1/y=1−∏(1−1/p_i) gives

    1/y=C₁/z−C₂/z²+[F(w)+C₃]/z³+O((1+L)³/z⁴),
    F(w)=Σ β_i³w_i²+Σ_(i≠j) β_i²β_j w_i.

The degree-two denominator term from the individual reciprocals cancels by the intercept relation. The linear terms from the two-factor products appear with plus sign in F. The remaining three-factor terms give C₃. All terms involving four or more reciprocals are O(z⁻⁴); the errors are uniform since ρ_i≥c and L=o(z).

Since d₀/(qd)≪q⁻³ we obtain z=C₁q+O(1+L²/q). For a fixed intercept, multiplying 1/q−1/y by z³ places F(w) in an interval of length O(1+(1+L)³/q). Every z lies on a fixed rational lattice for its ratio list. At fixed N the coefficients β_i and all w_i have a fixed common denominator. The lattice spacings and the denominator of F(w) are at least H^(−O_k(1)) and at most H^O_k(1), respectively, up to k-dependent constants. Indeed b_i may be chosen by clearing all β_i² denominators; these are fixed-size rational expressions of polynomial height in H. The denominator of z divides the numerator of the fixed rational Σ b_iρ_i and does not grow with N. Across one core P is comparable with q, so all height powers and the total number of allowed lists are q^o(1).

For fixed N freeze k−3 of the primes, with O((1+L)^(k−3)) choices. Eliminate one of the three remaining deviations by the intercept equation and use integer coordinates for the other two, subtracting floor(ρ_i z) from the corresponding primes. The quadratic part of F is positive definite. Clearing denominators gives, for any stated value in the interval, an integral binary equation

    aX²+bXY+c'Y²+uX+vY+w=n,        a>0,       d₁=4ac'−b²>0.

Its quadratic coefficients are ≤H^O_k(1) in magnitude; its linear coefficients are O(H^O_k(1)(1+L)) and the constant and value are O(H^O_k(1)(1+L)²). These bounds use the frozen deviations of size O(1+L), not the full scale P of the frozen primes. Completion of squares injects the solutions into

    [2d₁Y+(4av−2bu)]² + d₁[2(2aX+bY+u)]²
      =4d₁[4a(n−w)+u²]+(4av−2bu)².

The norm on the right is O(H^O_k(1)(1+L)²). For positive integers D,n' the number of solutions of x'²+D y'²=n' is O_ε((1+D)^O(1)(n')^ε). For primitive solutions y' is a unit modulo n', and x'/y' must solve v²≡−D mod n'. There are ≤2 roots per prime power outside 2D. At p|2D the number is ≤4p^floor(v_p(D)/2): for exponent at most v_p(D) this follows by direct divisibility, and above it one strips half the valuation if it is even and counts roots of a unit, allowing the p^floor(v_p(D)/2) lifts. A unit quadratic congruence has at most four roots modulo a power of two. Consequently the full root count is at most a polynomial in 1+D times 2^ω(n'). On a given root class a pair of solution vectors has determinant divisible by n' and of modulus at most n'/sqrt(D) by the ellipse norm. If D>1 only antipodes are possible; for D=1 equality requires orthogonality, allowing four vectors. The n'=1 case is direct. Sum over the square divisors for nonprimitive pairs and use τ(n')≪_ε(n')^ε; zero norm allows only one vector. This establishes a q^o(1) binary multiplicity, uniformly in all admissible lists.

The entire one-core count is therefore

    q^o(1) (1+L)^(k−3) (1+L²/q) (1+(1+L)³/q).

It covers all d₀≪q^(k−2) simultaneously. Division by the minimum defect ≫q^η yields a power saving by the strict exponent condition. The genuine core summation above finishes the proof.

## A short gap and an arbitrary comparable third factor

The third prime need not follow any prescribed rational proportion in this separate estimate. Fix κ>0 and mark r,r+b,s all in [κP,P], where P is their maximum and b≥1. At a given core B allow any assigned collection of at most q^(θ+o(1)) integer gaps b, θ≥0 fixed. This includes all 1≤b≤C P^θ. With α=131/208, the total marked weight is o(S_j(X)) on

    P³≤T_m≤P^(4−η),          η>α+θ.

For boundedly many assigned gaps this includes T_m≤P^(701/208−ε). For T_m/P³ tending to infinity the individual marked-pair defects tend to zero.

For fixed b the exact threshold for s is

    F_b(r)=q+q(q−1)(2r+b−1)/[r(r+b)−q(2r+b−1)],
    0<s−F_b(r)=s(s−1)/(s+xT_m)≪1/q.

Let D=sqrt(q(q−1)+b²/4), r_±=q−b/2±D and A_±=1±(2q−1)/(2D). The term after q is q(q−1)[A₊/(r−r₊)+A₋/(r−r₋)]. Both residues are nonnegative since 4D²−(2q−1)²=b²−1≥0, and 1≤A₊≤2. The denominator of the rational term is q(r−1)(r+b−1)/F_b(r), comparable with q² on genuine pairs since s≈q and s−F_b(r)≪1/q. As r₋<q<r (y≤P⁻(d)) and r−r₋≪q, we have r−r₊ positive and comparable with q. The comparison constants depend on x,κ alone.

Cover the permitted horizontal range by O_(x,κ)(1) dyads U<r−r₊≤2U with U comparable with q. Each has O(q^α(log q)^3) integer pairs in F_b(r)<s≤F_b(r)+C'/q uniformly over b. To verify this, count with the difference of the two floors. Its mean part is O(1). For each sawtooth shift ε'=0,C'/q, split the horizontal integers into classes modulo a fixed stride D₀. Write r−r₊=D₀(n+β) with −1<β≤0 and M=floor(U/D₀). Replacing the n-range by (M,2M] changes each bounded sawtooth sum by O(1). On [M,2M] the phase F_b(r₊+D₀(y+β))+ε' is positive and comparable with q. For h=1,...,5 the quantity M^h times its absolute hth derivative is likewise comparable with q, since both pole denominators are comparable with q, the first residue is ≥1 and there is no sign cancellation. These constants can be fixed independently of D₀ once M is large, since D₀M/U→1. Choose T=c' q to lower-bound all the scaled derivatives of orders zero to five, and choose D₀ sufficiently large that M≤T. The corrected Huxley sawtooth theorem gives O((MT)^(131/416)(log(MT))^(18627/8320)) per sum. Summing the fixed number of residue classes gives the claimed count. [Chern, corrected Lemma 2.1*](https://doi.org/10.1017/S0004972720000349)

Multiply by q^(θ+o(1)) for the assigned gaps; the true three-prime raw defect is ≫q^η. The same eligible-core comparison finishes the estimate, including nonadjacent triples with no gcd restrictions.

The exact replay tests true block defects, inverse slopes, the reciprocal expansion on rational rays, the two-pole numerator and residue identity, and binary representation counts. Its varying rational centres are examples for testing the algebra and do not establish a frequency at any fixed centre. Terminals without the indicated configurations, and deeper times even with them, remain open. No official root verdict is claimed.
