# A quadratic-length plateau in the Freiman groups of high-order prime moment curves

Fix an odd prime p, 1≤h≤p−2, put d=p−h−2, and take Γ_h={(x,…,x^h):x∈F_p}. For each s≥1 let M_s be the universal integral Freiman-s group. If p≥11 and h=p−3, the complete answer, at every s, is

| Order s | Group M_s |
| --- | --- |
| 1≤s<p−1 | ℤ^p |
| p−1≤s<(p²−1)/8 | ℤ⊕(ℤ/pℤ)^(p−2) |
| s≥(p²−1)/8 | ℤ⊕(ℤ/pℤ)^(p−3) |

Thus the first collision comes at p−1, and detecting the last extra additive coordinate takes precisely (p²−1)/8 terms. More generally if 0≤d≤p/8, every Γ_h is B_(p−2). All off-diagonal (p−1)-collisions, up to signs, are one repeated point against the other p−1 distinct parameters. For d=o(√p), the first p−1 quotient persists to order p²/8−O(d p^(3/2)), and the final physical group ℤ⊕(ℤ/pℤ)^h has appeared by p²/8+O(d p^(3/2)). For d=0 the first quotient is already final; the window concerns additional changes when d≥1. These high-order small-characteristic cases explain the size hypothesis in [the h+1 large-field result](UniformMomentFreimanGroup.md).

## Signed multiplicities and polynomials

A collision is given by an integer vector w indexed by F_p, of sum zero, with s'=(1/2)Σ|w(x)|≤s, such that Σ_x x^j w(x)=0 in F_p for 1≤j≤h. Padding both sides realizes every such relation at order s. Its reduction w mod p is exactly a polynomial f of degree ≤d. Indeed write f(X)=Σ_(u=0)^(p−1) c_u X^u. The j-th moment for 0≤j≤h picks out −c_(p−1−j), since 0≤u+j<2(p−1) and Σ1=0 in the field. Conversely all these moments vanish for a degree-≤d polynomial.

For s<p−1, the zero polynomial gives no nonzero integer relation because |w(x)|<p. A nonzero constant polynomial c, 1≤c<p, requires at least c(p−c)≥p−1 terms on each side when s<p: all w(x) are c or c−p and exactly c are negative. At order p−1 equality forces c=1 or p−1, producing just the templates p e_a−Σ_x e_x. Their quotient group is ℤ⊕(ℤ/pℤ)^(p−2). Indeed their differences give p(e_a−e_b)=0; on the p−1 independent difference generators the remaining relation is their sum zero, independent modulo p.

If f is nonconstant of degree at most d, with circular absolute value |z|_p=min(z,p−z) for least representatives, then for every positive integer t≤(p−1)/2

    2s' ≥ Σ_x |f(x)|_p ≥ Σ_(j=1)^t [p−(2j−1)d] = tp−dt².

At most (2j−1)d field elements map to the 2j−1 values of circular absolute value below j. For p≥11 and d≤p/8, taking t=4 gives 2s'>2p−2. The remaining smaller p with integer d≤p/8 have d=0. This proves the sharp first threshold in the stated regime.

For h=p−3, nonconstant f must be linear and hence permutes F_p. Therefore Σ_x|f(x)|_p=(p²−1)/4. Its centered representatives are balanced and realize this exact weight, proving the second threshold. For groups beyond order p−1 one only needs the residue spans: any degree-zero vector reducing to a constant is already a combination of the p−1 templates, since their differences include p(e_a−e_b). Once one nonconstant linear residue vector occurs, its affine translates span every degree-≤1 polynomial. This proves the full table.

## The general exact algebraic characterization beyond p−1

At each s≥p−1 let b_s be the highest degree among residue polynomials f of any admissible signed relation of weight ≤2s (including degree zero from the preceding templates). Their span is precisely every polynomial of degree ≤b_s. The affine parameter action preserves the span, and a polynomial with degree b<p−1 generates by successive translation differences polynomials of degrees b−1,…,0, since all those leading integers are nonzero mod p. The mod-p degree-zero lattice has dimension p−1. Quotienting by the relation span of dimension b_s+1 gives

    M_s ≅ ℤ⊕(ℤ/pℤ)^(p−2−b_s).

This reduces the whole spectrum to balanced integral weights of specified-degree residue polynomials. In particular the last transition occurs at the minimum such half-weight among degree-exactly-d polynomials when d≥1.

## Uniform localisation near p²/8 at low redundancy

For any nonconstant polynomial f with degree e≤d<p the classical Weil bound gives |Σ_x exp(2πikf(x)/p)|≤(e−1)√p for 1≤k<p. The nonconstant normalized Fourier coefficients of ψ(u)=|u|_p have total absolute value O(p): its discrete second difference has absolute sum ≤4, so the coefficient at k has size O(p/min(k,p−k)²). The constant coefficient times p is (p²−1)/4. Consequently

    Σ_x |f(x)|_p = (p²−1)/4 + O((e−1)p^(3/2))

uniformly in f and in its constant term. This gives the lower cutoff for any new nonconstant relation.

There is always a constant b∈F_p for which the centered representatives of f(x)+b sum exactly zero. At each b this sum is a multiple of p, since e<p−1 and the field sum is zero. Dividing by p, the change on increasing b by one is 1 minus the number of sites crossing from the top centered representative to the bottom. Every upward increment is at most one. The average over b is zero, since each site runs through all centered residues. A nonconstant periodic integer walk with average zero and upward increments at most one must attain zero. For constant walk it is already zero. Choosing this b for any polynomial of exact degree d yields the required exact balanced lift with half-weight (p²−1)/8+O((d−1)p^(3/2)). The preceding residue-span formula then gives the upper cutoff.

The reference used for the additive character bound is the standard Weil bound for polynomial exponential sums over a prime field with degree strictly below the characteristic. The exact high-order table and the integer plateau test before this last section use only interpolation and counting.

## Reproducible small-field checks

For an exact minimum at a fixed degree, represent the p residual values by z_i∈{0,…,p−1}, with Σz_i=ap. Optimal balanced lifting makes the a largest z_i negative by subtracting p and keeps the others nonnegative. Any lift with a coordinate outside [−p+1,p−1] improves by moving p units towards zero together with an opposite-sign coordinate. Once restricted to the stated interval, each nonzero residue has just the two choices z_i and z_i−p, and the largest negatives minimize total positive mass. A zero residue need never be made negative in the optimum.

The companion [finite enumeration](prime_moment_freiman_spectrum.js) uses parameter translation to remove the next-to-leading coefficient and multiplicative parameter/overall sign symmetry to reduce leading coefficients. For p=17, the minimal collision orders with reduction of exact degrees 1,2,3,4 are respectively 36,30,22,20. For p=43, the first three are 231,200,174. Minimal collision orders for degree two at p=73 and 97 are 600 and 1074. All verified minima and attaining polynomials appear in the machine receipt.
