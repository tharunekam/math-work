# Triangularity of the decimal difference over the p-adic integers

Let T(n)=n(n+1)/2 and Y(n)=D(T(n)). There exists a natural density η₅ for Y(n) to be triangular over the 5-adic integers. Two independently derived, exact finite computations enclose it by

    0.482106794837900 ≤ η₅ ≤ 0.482106795012410.

For any finite set S of odd primes other than 5, the natural density of indices for which Y(n) is triangular over the integers of every local field at 2, 5 and the primes in S is exactly

    η₅ · ∏_{p∈S} p/(2(p+1)).

Here “triangular over the p-adic integers” means Y=j(j+1)/2 for some j in Z_p. No single finite set of such local tests rules out more than a proper fraction of all indices. The unrestricted integral solutions themselves have density zero, as proved in [DISTRIBUTION.md](../DISTRIBUTION.md).

## The ramified decimal prime

The odd-prime condition is equivalent to 8Y+1 being a square. For p=5 and a nonzero discriminant this means its valuation is even and its unit factor is 1 or 4 modulo 5. Indeed a nonzero square unit modulo any odd p lifts to a p-adic square by successively correcting its root modulo higher powers; the root derivative 2x is a unit. At p=2, 8Y+1 is always 1 modulo 8 and has an odd 2-adic square root, giving a 2-adic triangular index.

For each r≥1 use P_r=2·10^(r+1). The triangular input modulo 10^(r+1) is periodic in n with period P_r. Apart from a finite initial set, its r+1 low digits, padded as necessary, determine Y modulo 10^r. Mark each residue n mod P_r as pass, fail or unresolved according to the first nonzero base-5 place of 8Y+1, leaving unresolved precisely 5^r∣8Y+1. Pass and fail persist under every lift n→n+hP_r.

The unresolved fractions go to zero geometrically. There are 2^r possible r-digit residues of Y satisfying the single congruence modulo 5^r. For each, choose the units digit of the input in 10 ways. Each of r prescribed absolute differences gives at most two choices for the next input digit. This bounds the number of length-(r+1) input words by 10·4^r. Write a=r+1. The number of n mod 2·10^a having T(n)=m mod 10^a is twice the number of roots of x²=8m+1 mod 5^a: modulo 2^a the triangular map has two preimages mod 2^(a+1), and the odd-prime change of variables x=2n+1 is a bijection modulo 5^a. The 2-part count follows since x²=1+8m mod 2^(a+3) has four roots and x=2n+1 mod 2^(a+2) identifies pairs of roots differing by 2^(a+2). The prime-5 fiber is at most 2·5^(a/2). The unresolved fraction is thus at most 2√5·(2/√5)^r. Squeezing the number of successful integers between the permanent-pass and the non-fail periodic counts proves existence of η₅ with an effective enclosure at every r.

## Independent enumeration

The first algorithm lifts only unresolved residue classes of n and evaluates T(n) with arbitrary-precision integers. Its children inherit the previously fixed digits and add one new adjacent difference. The second never enumerates n. It lifts the decimal digits of m and weights each word by the exact number of triangular preimages. For the 5-part, a discriminant divisible by 5^a contributes 5^floor(a/2) roots. When v<a it contributes zero for odd v or nonsquare unit and 2·5^(v/2) otherwise. The 2-part supplies a factor of two. All intermediate integers in this second implementation are within the exact integer range of its Number representation for the asserted 14 layers. The two methods agree separately on the pass, fail and unresolved counts at every layer. At r=14 the counts are 964213589675800, 1035786409975180 and 349020 out of 2000000000000000. The two endpoints above are the exact rational fractions written as terminating decimals.

Run `node verify.mjs` to reproduce [every count](levels.json). The finite computation is sufficient for the displayed enclosure; the geometric tail bound proves the limiting density itself exists.

## Independence from every fixed set of other local fields

For any odd p≠5, the [fixed-modulus equidistribution theorem](../DISTRIBUTION.md) makes Y uniform mod p^a on every fixed index progression. Its discriminant 8Y+1 is also uniform. The density of the nonzero squares in Z_p with their normalized Haar measure is

    Σ_{j≥0} p^(−2j)·(p−1)/(2p) = p/(2(p+1)).

Condition first on the finite 5-adic decision at level r and on finite levels at every p∈S. Partition by the fixed progressions modulo P_r and apply equidistribution and the Chinese remainder theorem to ∏p^a. The factors for the primes in S are independent of the decimal progression. The unresolved density for each of those primes at precision a is p^(−a), and that for 5 tends to zero by the explicit bound above. Taking these limits for the fixed finite set gives the claimed product.
