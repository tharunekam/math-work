# Integer outputs of moving real polynomials on ordinary B₂, B₃ and B₄ rows

Fix a₀>0. For h=2,3,4 let P be any real polynomial of degree h whose leading coefficient a has |a|≥a₀, I any physical interval of diameter R, and A any B_h set of integers. Let m count the distinct points of A∩I∩P(ℤ). Uniformly over P,I,A as R→∞,

* h=2 gives m≤R^(1/2) exp[−((log 2)/4−o(1)) log R/log log R].
* h=3 gives m≤R^(1/3)(log log R)^(−1/24+o(1)).
* h=4 gives m≤R^(1/4)(log log R)^(−1/72+o(1)).

The polynomials, all their coefficients, and all integer arguments may vary independently between intervals. No integer-valuedness on unselected arguments is assumed. Values at matched arguments are exact integers. The estimates therefore include every moving integral polynomial of the indicated degree. The h=3 integer-coefficient proof and its checked interpolation constant are in `MovingIntegralCubicImage.md` and `CubicImageRankBound.lean`.

## Four or five nearby inputs force one small denominator for the full polynomial

Select one integer input for each matched output. For general degree h, writing t for the midpoint of I, factor P(z)−t=a∏(z−zᵢ) over ℂ. Every selected real z is within T=(R/(2|a|))^(1/h) of some root. These input integers therefore lie in the union of h real intervals of length ≤2T, centered at the real parts of the roots. One such interval contains at least m/h of them. Sort these and divide into disjoint consecutive blocks of h+1. The sum of the block spans is ≤2T. For m≥2h(h+1), one block has span ≤C_h T/m. Its Vandermonde determinant is a nonzero integer of magnitude ≤(C_h T/m)^{h(h+1)/2}. Solving for the coefficients with these h+1 exact integer outputs proves that some positive integer q of at most that size clears every coefficient of P. In particular the input translations, even when arbitrarily large, do not affect this denominator estimate.

On the whole sorted matched input row choose h+1 terms separated in rank by k=⌊(m−1)/h⌋. Each input gap is ≥k. Lagrange interpolation after subtracting t gives |a|≤(R/2)·2^h/(h! k^h) ≤C_h R/m^h. Thus the cleared polynomial qP has nonzero integer leading coefficient A=qa and the only bad primes for reducing these exact outputs are divisors of qA. Under the near-critical assumption m>R^(1/h)/s, the above estimates bound q≤C_{h,a₀}s^{h(h+1)/2} and |A|≤C_{h,a₀}s^{h(h+3)/2}.

## A finite-field obstruction for every coefficient vector of the given degree

At each p≡1 mod h with p>h, p∤qA, write f=q⁻¹(qP) over Fₚ and k=(p−1)/h. For j=1,…,k−1 the sum of f(x)^j over x∈Fₚ vanishes since its degree is strictly below p−1. At j=k the sum equals minus the nonzero leading coefficient raised to the kth power. Newton's identities for F(X)=∏_{x∈Fₚ}(X−f(x)) imply that its first k−1 subleading coefficients vanish and its kth is nonzero. Consequently F(X)−(X^p−X) is nonzero of degree p−k. Every value of f is its root, so the local site palette size is ≤p−(p−1)/h. This proof needs no factorization type, splitting-field bound or estimate whose constant depends on the other polynomial coefficients.

## Second and fourth physical moments

Write μ for uniform mass on the m matched sites modulo a product M of the good primes. For h=2, B₂ gives uniqueness of nonzero physical differences. Orthogonality gives Σχ|μ̂(χ)|²≤2R/m²+M/m. A single occupied palette of size sₚ mod p therefore tensors to Σχ|μ̂(χ)|²≥∏ₚ p/sₚ, by applying Cauchy to the full CRT support. This step allows arbitrary correlations between the residue coordinates.

For h=3 use the fourth physical moment in `HereditaryResidueSieve.md`: Σχ|μ̂|⁴≤24R/m³+2M/m². The same proved dual palette inequality gives Σχ|μ̂|⁴≥∏ₚ[1+(p/sₚ−1)²/(p−1)].

For h=4, consider an ordered physical comparison a+b−c−d=u. At nonzero u all comparisons with disjoint positive and negative multisets share the same positive multiset and same negative multiset. Comparing two records gives an equality of four-term sums; canceling the disjoint positive and negative parts makes their signed multiplicities unique. Hence at most four ordered proper records occur per nonzero u. A record with a shared vertex is among at most 4m³ ordered records in the entire row, irrespective of u, by choosing one of the four cross identifications. At u=0 there are ≤2m² records by B₂. In the interval [−2R,2R] there are at most 4R/M nonzero multiples of M. Therefore Σχ|μ̂(χ)|⁴≤16R/m⁴+6M/m. The same tensor lower bound applies, now to an ordinary B₄ row at its quartic scale.

## Prime products and the exponents

For h=3 or 4 put y=(log R)/10 and take the good primes p≤y, p≡1 mod h. Their product M≤R^{1/10+o(1)}. The elementary packing of m distinct h-term multisets in an interval of length hR gives m=O_h(R^{1/h}), so in both physical fourth-moment estimates the entire upper bound is O_h(R/m^h). If the claimed bound did not already hold, use s=(log y)^c for a constant at least the displayed saving exponent. Then q,|A| are bounded by fixed powers of log y. The omitted primes dividing qA have reciprocal sum o(log log y). The local fourth factor is at least 1+(p−1)/((h−1)p+1)². Mertens in the progression 1 mod h gives product ≥(log y)^{1/((h−1)²φ(h))−o(1)}. Taking hth roots gives the stated 1/24 and 1/72.

For h=2 fix t<1/2 and use y=t log R. If m>R^(1/2) exp[−((log 2)/4) log R/log log R], then log(q|A|)=O_{a₀}(log R/log log R). The prime factors of qA in [√y,y] number O(log R/(log log R)²), and there are at most √y smaller prime divisors. This omits o(y/log y) primes. The remaining primes each have the local factor at least 2p/(p+1), whose product has log ≥(t log 2−o(1))log R/log log R. As M≤R^{t+o(1)}, the second-moment upper bound is O(R/m²). Take a square root, then let t increase to 1/2.

The same exponents hold for a slowly decreasing lower bound on |a|. For h=2 it suffices that log(2+1/|a|)=o(log R). For h=3,4 it suffices that log log log(e^{e^e}+1/|a|)=o(log log log R), since for any integer d the reciprocal sum over p|d is at most log log log(e^{e^e}+|d|)+O(1). This last bound follows by splitting at log(2+|d|), using Mertens below the split and the bound on the number of prime factors above it.

Croot, Mao, Pohoata, Sheffer and Yip, *A combinatorial large sieve for Sidon sets, distances, and norm forms*, arXiv:2606.17487v2, give the Sidon palette bound in their Theorem 1.1 and quantitative B₃ and B₄ estimates for monomials in Theorems 1.7 and 1.8. Their Remark 3.5 explains the role of local estimates for other polynomials. The moving real-coefficient and input-denominator arguments here are about exact integer subimages in physical intervals.
