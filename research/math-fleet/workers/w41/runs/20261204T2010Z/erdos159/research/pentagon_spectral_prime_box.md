# Erdős 159 • Independent sets in both prime-field polarity orbits

This note proves an independent-set bound for graphs having an orthogonal representation in dimension three over each prime field. It also explains how the square-field construction in the accompanying polarity note gives the same bound. This is a restricted representation hypothesis. The general near-quadratic induced graph from Erdős 159 has no known such representation of sufficiently small order. The result below is a mathematical argument with finite numerical checks. No Lean verification is claimed.

## Primitive integer boxes

Let p be a sufficiently large odd prime, L = floor(sqrt(p)/3), and put Q(x,y,z) = x²+y²+z² on F_p³. For each quadratic character sign separately, there are Ω(p^(3/2)) projective points of that sign with mutually nonzero dot products. The constants are absolute. Mubayi and Williford studied large independent sets in the ambient Erdős–Rényi orthogonal polarity graph, DOI 10.1002/jgt.20251. We supply the orbitwise argument we use here and make no priority claim.

Take x,y,z in the integer interval [1,L]. Every dot product of two such triples is between 3 and 3L² < p, including each self-product. Primitive integer triples in the box give distinct projective points. Indeed their 2×2 minors have absolute value below p, so projective proportionality modulo p implies rational proportionality, and positive primitive triples on the same rational line agree.

Write χ for the quadratic character, extended by χ(0)=0. For t in F_p put S(t) = Σ_{j=1}^L exp(2πitj²/p). Let E count tuples in [1,L]^4 with x²−y² = z²−w². Modular equality here is integer equality since 2L² < p. Orthogonality gives Σ|S|² = pL and Σ|S|⁴ = pE. The nonzero Fourier coefficients of χ, using the unnormalized transform, have absolute value sqrt(p). Indeed the coefficient at zero vanishes, substitution by a scalar permutes all nonzero coefficients up to sign, and Parseval gives total squared norm p(p−1). Fourier inversion, the triangle inequality and Cauchy–Schwarz give

    |Σ_{x,y,z} χ(Q(x,y,z))| ≤ p^(−1/2) Σ_t |S(t)|³ ≤ sqrt(p L E).

The zero difference contributes L² to E. For a positive difference, write (x−y)(x+y)=(z−w)(z+w) with all four factors between 1 and M=2L. The map from a quadruple to these factors is injective. The count with negative difference is equal. All positive ab=cd with factors at most M number at most 2M² Σ_{k=1}^M (1/k). To see this, write a=ug, c=vg with u,v coprime. Then b=vh,d=uh. With k=max(u,v), each of g and h has at most M/k choices and there are at most 2k choices for (u,v). Consequently E ≤ L² [1+16(1+log(2L))].

The character sum is O(p^(5/4) sqrt(log p)) = o(L³). No box entry has zero norm, so each sign occurs on at least (L³−sqrt(p L E))/2 triples. The number of nonprimitive triples is at most L³ Σ_{d≥2} d^(−3) ≤ L³/4 by isolating d=2 and integrating from 2. Each sign therefore has at least L³/4 − sqrt(p L E)/2 distinct primitive representatives. This proves the asserted order in each orbit.

## Consequence for graphs with an orthogonal representation

Write ER_q for the simple graph of projective points in F_q³ joined by orthogonality, with loops removed. Let Y be any simple graph with a graph homomorphism to ER_q, where q is an odd prime or an odd square prime power. Then α(Y) ≥ c |V(Y)|/sqrt(q) for an absolute c>0.

For q prime the construction above supplies a positive constant times q^(3/2) independent points of each nonzero norm type. For q=s² and x in F_s with b=1+x² nonzero, the points [1,x,y] can be selected using nonreciprocal multiplicative F_s* cosets as in the accompanying polarity note. For clarity, for either norm sign there are at least (q−5)/2 eligible nonzero y prior to coset selection. The sum of χ(y²+b) over F_q equals −1 by counting (u−y)(u+y)=b. There are two zeros because −b is a nonzero subfield element and hence a square in F_q. Excluding y=0 loses at most one. Discarding the two self-inverse cosets loses at most 2(s−1) choices per x. Pair the other cosets with their inverses and keep the larger eligible side, measured on pairs (x,y) jointly. This selects Ω(s³) points of each given sign. For retained y,y' their product is outside F_s, ensuring 1+xx'+yy' is nonzero. All asymptotic constants can be decreased to cover the finitely many smaller fields with the elementary bound α(Y) ≥ |Y|/|V(ER_q)| obtained by choosing a largest fiber.

On each nonzero norm type, the orthogonal group acts transitively. Normalize representatives u,w to a common norm c. If Q(u−w)≠0, reflection across the hyperplane perpendicular to u−w sends u to w. Otherwise Q(u+w)=4c≠0 and reflection across the hyperplane perpendicular to u+w sends u to −w. A random orthogonal translate of an independent set thus captures a probability Ω(q^(−1/2)) at each image point of its type, since the whole plane has q²+q+1 points. Pull back the translate to Y. Distinct isotropic points cannot be perpendicular since an entirely isotropic two-space would lie in its one-dimensional orthogonal complement. All fibers over isotropic points together are therefore independent. Choosing the image type carrying the most vertices proves the bound.

In particular a graph with n vertices and independence number a admitting one of these representations satisfies q ≥ c²(n/a)². For n=a^(2−o(1)), its ambient projective plane must have n^(2−o(1)) or more points. This estimate alone gives no construction of a representation.

## Finite replay

Run `node pentagon_spectral_prime_box_check.js`. The adjacent JSON stores the exact output. The program checks primitivity, quadratic characters, projective uniqueness, additive energies and the finite character-sum inequality. Small fields receive exhaustive pairwise orthogonality checks on the whole primitive box. In the larger fields the code checks the uniform positive dot-product bound via 3L² < p.
