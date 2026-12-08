# An exact divisor search through eight effective prime factors

Fix five distinct integer columns c₀,…,c₄. Write xᵢ=uᵢ/q for square roots of t+cᵢ in lowest terms. All denominators agree. An odd prime factor of q contributes one sign pattern on the five numerators, up to reversing all five signs. The prime 2 contributes a sign pattern when 4 divides q. This gives at most ω(q) effective patterns for odd q and ω(q/2) for even q. Repeated patterns may be counted just once.

## Why a four-cycle exists

The 16 projective sign patterns form F₂⁴. For each of the 15 disjoint edge pairs {a,d},{b,c} on five labels, project each pattern to the two bits recording disagreement at those edges. Any set of up to eight projective patterns omits a quadrant in at least one of these projections. One exact check fixes one pattern to zero by translating, enumerates the 6,435 subsets of size eight containing zero, and checks all fifteen projections. Smaller nonempty sets extend to size eight. Some nine-pattern sets meet all quadrants, so this threshold is sharp for this criterion. The test is independent of the column values.

Choose individual signs for the five rational roots so the missing quadrant is simultaneous disagreement for the chosen two edges. At every effective prime, the local root signs sᵢ then satisfy

    sₐs_b + s_cs_d − sₐs_c − s_bs_d = (sₐ−s_d)(s_b−s_c) = 0.

Define A,B,C,D to be the resulting signed rational roots. None of their pairwise sums or differences vanishes because the columns are distinct. Set

    T=(A+B)(C+D),  U=(A+C)(B+D),  S=(A+D)(B+C),  r=T/U.

## Why the reduced ratio ranges over fixed divisors

For odd q, factor |(uᵢ+uⱼ)(uᵢ−uⱼ)|=|cᵢ−cⱼ|q². The two factors have gcd coprime to q. If q is even, divide both factors and q by 2 first. The resulting factors have gcd coprime to q/2: each odd prime dividing q is excluded by the unit numerators, and one of the two half-factors is odd. Assign every full prime-power block of the resulting denominator Q to the factor it divides. This gives |xᵢ+xⱼ|=(aᵢⱼ/bᵢⱼ)gᵢⱼ, with aᵢⱼbᵢⱼ=Q and gᵢⱼ a positive divisor of |cᵢ−cⱼ|. For each prime-power block its exponent has opposite signs in aᵢⱼ/bᵢⱼ according to the local edge sign sᵢsⱼ. The four-cycle equality cancels those contributions exactly. Consequently r=m/n in reduced terms, with signed nonzero m dividing L and positive n dividing H, where

    L=(a−b)(c−d),  H=(a−c)(d−b),  K=(a−d)(c−b)=L+H.

Here lower-case a,b,c,d denote the integer columns. The integral factorization and the cancellation after multiplying two lists of edges have a [Lean proof](https://github.com/tharunekam/math-work/blob/80f434e04df8d2c4e11ee724a245372fc771980f/lemmas/EdgeMultiplicativeRelation.lean).

## Recovering the row

Multiplying signed root sums and differences gives S(T−U)=K and T(S−U)=L. Thus m≠n and

    (U/n)² = (H/n + L/m)/(m−n).

Enumerate each coprime positive pair with |m| dividing |L| and n dividing |H| by assigning each prime entirely to at most one side. Test both signs of m. A nonzero square value of (H/n + L/m)(m−n) is equivalent to this ratio being a nonzero rational square. Take s=|U/n|, so T²=m²s², and put Z=T². The positive square y=(A+B)² satisfies

    (Z−(c−d)²)y² − 2(a+b−c−d) Z y + ((a−b)²−Z)Z = 0.

This follows by writing A=(X+(a−b)/X)/2 and C=(T/X+(c−d)X/T)/2 for X=A+B and using A²−C²=a−c. If all three coefficients vanished, a+b=c+d and (a−b)²=(c−d)² would force the two unordered pairs to coincide. Solve the quadratic or linear case exactly over Q. For every positive square y, recover t=A²−a and check every original column independently. Zero square entries and negative t are permitted.

## First catalogue result

For table 2 in the 71-grid Urpala–Egense catalogue, all 45 four-cycle plans over its six columns tested 246,835,168 positive primitive divisor ratios and both signs. Exactly 2,860 signed ratios passed the nonzero square test. Reconstruction recovered all four published rows and found no additional row meeting four of the columns within these cycle conditions. In particular any new row meeting at least five columns on this table must have at least nine effective prime factors. This is an exclusion for these columns; other five-column sets remain available for the original problem.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror primitive_ratios.cpp -o primitive-ratios
    python3 cycle_ratios.py --seeds ../../rational-fifth-row/seeds.json --table 2 --engine ./primitive-ratios --output table2.json
    python3 split_support.py

The fixed-width engine checks both input products against its signed-arithmetic bound before enumerating. The Python reconstruction and sign controls use arbitrary-precision integers. A manufactured row with reduced root denominator 15,015, independently verified to have no signed root-pair or signed disjoint-product collision, is recovered from its cycle ratios.
