# A uniform effective search for rational square rows with fourteen denominator primes

For any five distinct fixed integer columns there is an explicit finite search for every rational square row with at most fourteen effective denominator prime factors. The primes and their exponents need not be specified. The same conclusion holds whenever the union of the occupied denominator sign patterns and the real sign pattern has at most fifteen elements. The construction is a direct specialization of Runge's method to this curve. [General background, Aaron Levin](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.634.pdf)

Translate the columns to d₀=0,d₁,…,d₄. Write X=x₀², xᵢ²=X+dᵢ, with nonnegative rational roots of common reduced denominator q. There are sixteen simultaneous sign choices v modulo reversing all five signs. For an even subset S of the five labels put x_S=∏_{i∈S}xᵢ, w=|S|/2, and χ_S(v)=∏_{i∈S}vᵢ. The sixteen characters χ_S are all the characters of this sign group. At infinity on the positive real branch,

    x_S = X^w F_S(1/X),      F_S(z)=∏_{i∈S}(1+dᵢz)^(1/2).

Choose P(X)=Σ_{j=1}^6 a_j X^j, nonzero. For each of the five subsets of size four impose the homogeneous rational equation

    Σ_{j=1}^6 a_j [z^(j−1)] 1/F_S(z) = 0.

Five equations in six coefficients admit a nonzero solution. For each even S let P_S be the polynomial part of P(X)/(X^w F_S(1/X)) at infinity. When w=2 the equation removes its X⁻¹ term; for w≤1 no such constraint is needed. Thus P_S x_S has the same positive-degree Laurent terms as P on the positive branch. Scale all P_S and P together to make their coefficients integral. Set

    H_s = Σ_{S even} χ_S(s) P_S(X) x_S.

At the branch v its positive Laurent terms are Σ_S χ_S(s)χ_S(v)P. This is 16P at v=s and zero at every other branch. In particular H_s is nonconstant, with only one pole at infinity. Every monomial X^k x_S in it satisfies k+w≤6.

## Denominators

At an odd prime p dividing q write e=v_p(q). Then v_p(1/X)=2e. Each xᵢ/x₀ is the convergent square root of 1+dᵢ/X having its particular local sign. The binomial coefficients of (1+z)^(1/2) are p-integral. This also holds when p divides a column difference. If s differs from that local pattern all negative powers of 1/X cancel, so H_s is p-integral. At primes outside 2q the defining integral polynomial gives the same conclusion directly.

When 4 divides q the binomial expansions converge over Q₂, with one projective sign pattern; select s different from that pattern. For the product expansion F_S(z), its n-th coefficient has 2-adic valuation at least −2n, since the half-binomial coefficients have only dyadic denominators bounded by 4ⁿ. For X^k x_S, at a surviving exponent ℓ=n−k−w≥0 of z=1/X the valuation is at least −2(k+w)+(2e−2)ℓ≥−12. Hence 2¹²H_s is 2-integral. When 2 exactly divides q, every defining monomial has denominator valuation at most 2(k+w)≤12, so no sign need be avoided at two. When q is odd there is no denominator at two. Thus 2¹²H_s is an integer whenever s avoids the occupied effective patterns. Each odd divisor of q contributes at most one pattern, and 2 contributes one when 4 divides q.

## The real bound and the finite search

Put C=max(1,max|dᵢ|) and write P_S(X)=Σ_k h_{S,k} X^k. The explicit integer

    B = Σ_{S,k} |h_{S,k}|(2C)^k(3C)^w

bounds |H_s| for all nonnegative rational-root rows when s differs from the positive real branch. For 0≤X≤2C, bound each individual root by √(3C). For X>2C set z=1/X. On the closed disc |z|≤1/(2C), the analytic square roots of 1+dᵢz with value 1 at zero exist. After cancellation H_s is regular at zero. On the boundary |z|=1/(2C), the same estimate (2C)^k(3C)^w applies to every term. The maximum modulus principle proves the bound throughout the disc. The case X=0 uses the first bound; its common denominator is 1.

With at most fourteen effective denominator primes there is a sign pattern s outside both the occupied patterns and the real branch. Enumerate the fifteen choices s different from the real branch and all integers |j|≤2¹²B. Eliminate radicals from 2¹²H_s−j by successively replacing A+xᵢB with A²−(X+dᵢ)B², keeping the symbol X for the common row parameter. The resulting polynomial in X is nonzero. The square classes X+dᵢ are independent in Q(X) by their distinct simple zeros, and H_s has a genuine pole. Factor over Q, retain rational roots, and directly check all five squares. The size of B can make this search impractical. The computations reported here construct and verify the auxiliary functions; they do not exhaust this integer interval on the published grids.

The script checks the Laurent cancellation separately at all sixteen branches. Three CRT fixtures with fourteen effective primes exercise odd q, twice an odd q, and a nontrivial power of two. Their root denominators and coefficient-vector checksums are in fourteen-prime-controls.json. Run with Python 3 and SymPy:

    python3 runge_columns.py --output fourteen-prime-controls.json
