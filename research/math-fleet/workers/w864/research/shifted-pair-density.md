# A square-root bound for a fixed multiplier

Fix u≥1. The number of positive integers L≤X for which (uL)⁴+1 has a factorization (1+La)(1+Lb) with positive integers a,b is O_{u,ε}(X^(1/2+ε)) for each ε>0. There is no primality condition on L or either factor. Combined with fixed-even-multipliers.md, for each fixed even u the number of prime L≤X giving a composite base-3 Fermat pass for k=uL satisfies the same bound. This is a counting result and leaves the existence question open.

Order a≤b and put H=(a+b)/L. Expanding the product proves that H is a positive integer, ab=u⁴L²−H, and a≤u²L. The factor 1+La divides a⁴+u⁴: multiply (uL)⁴+1 by a⁴ and reduce using La≡−1. For a≤Y there are O_{u,ε}(Y^(1+ε)) pairs (a,L), by the divisor bound on a⁴+u⁴, since (the divisor−1)/a determines L.

For a>Y we have H≤u²+u⁴X/Y. Completing the square gives

    (2a−HL)² − (H²−4u⁴)L² = 4H.

Write D=H²−4u⁴. If D<0 then H<2u² and L²≤4H. The case D=0 would make 8u² a square. Positive square D allows only finitely many H for this u by (H−√D)(H+√D)=4u⁴, and each then gives finitely many L by factoring 4H in the displayed equation.

For nonsquare D>0, in the maximal order of the real quadratic field ℚ(√D) take the algebraic integer α=2a−HL+L√D. Its norm is 4H. There are at most τ(4H) integral ideals with that norm. Indeed each rational prime of exponent e in 4H gives at most e+1 choices, by the split, inert, and ramified cases and unique factorization of ideals. This bound is uniform in D and remains valid when D has a square factor. Two generators of a given ideal of this norm differ by a norm-one unit. If the larger ratio of their absolute values is r>1, then r+1/r is a rational integer at least 3, by the integral trace after choosing sign. Hence r≥(3+√5)/2. Since a≤u²L and H>2u², both |α| and |α′| are at most 3HX, and the norm gives |α|≥4/(3X). Geometric spacing bounds the number of eligible generators per ideal by O(log(2HX)), counting both signs. The element determines L and a uniquely for fixed H by uniqueness of rational coefficients in ℚ(√D).

Summing over H gives O_{u,ε}((1+X/Y)^(1+ε) log(2X)) possibilities on this side. Set Y=√X and take the internal ε sufficiently small. In the fixed-even application, every sufficiently large candidate prime L has exactly two prime factors of this shifted form by the local-order argument, so only a fixed finite set can lie outside this estimate.

An independent review checked the exceptional discriminants, unit spacing and the use of the maximal order. The independent integer enumeration covers every factorization for 1≤u≤7 and 1≤L≤512, verifies the congruence and norm identities, and finds 137 factorizations. It is a bounded check of the identities.
