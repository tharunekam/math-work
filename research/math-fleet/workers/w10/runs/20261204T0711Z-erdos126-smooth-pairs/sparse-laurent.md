# Primitive divisors obstruct sparse odd Laurent orbits

Let q=u/v>1 be rational in lowest terms and e₁<⋯<eₙ be arbitrary integers. Suppose F(X)=X^ℓ H(X²), with ℓ an odd integer and H∈Q[T] of degree m. If A={F(q^{eᵢ})} consists of n distinct positive integers, then the prime divisors of its off-diagonal pair sums number at least n−m−3. The bound is uniform in the exponents, the rational coefficients and q.

Fix j≥m+2 and set d=eⱼ−e₁. Except possibly at d=1 and d=3, the Bang–Zsigmondy theorem gives a primitive prime p dividing u^{2d}−v^{2d}. It does not divide uv and q has order exactly 2d in the residue field. In particular p is odd. The first j−1 exponents lie in an interval of length strictly less than d; hence the nodes q^{2eᵢ} for i<j are distinct modulo p. At each node, H(q^{2eᵢ})=q^{−ℓeᵢ}F(q^{eᵢ}) belongs to the p-adic integers. Any m+1 nodes have a Vandermonde determinant that is a p-adic unit. Interpolation proves that every coefficient of H belongs to the p-adic integers, even when its original rational presentation has large denominators. Since q^{eⱼ}=−q^{e₁} modulo p and ℓ is odd, F(q^{eⱼ})+F(q^{e₁}) vanishes modulo p. Distinct d give distinct primes by their orders. There are n−m−1 eligible j before discarding at most two exceptional indices.

The classical primitive-divisor exceptions for exponent at least two are exponent two when u+v is a power of two, and exponent six for (u,v)=(2,1). See Theorem 13 in Győry and Smyth, *The divisibility of aⁿ−bⁿ by powers of n*. <https://www.maths.ed.ac.uk/~chris/papers/n_squared6.pdf>

This excludes sparse reciprocal traces Cqᵉ+Dq⁻ᵉ and fixed-width odd Laurent transforms as little-o witnesses. It also excludes widths m≤(1−δ)n for any fixed δ>0. It does not constrain general affine translations or prove an inequality for arbitrary integer sets.

The prior W07 construction/NONLINEAR.md already proved the n−4 lower bound for Cqᵉ+Dq⁻ᵉ with sparse exponents and rational scaling, and a sharper 2n−5 bound when C=D. Those two-term cases are prior work. The interpolation argument above addresses rational odd Laurent polynomials with more terms and growing exponent width.
