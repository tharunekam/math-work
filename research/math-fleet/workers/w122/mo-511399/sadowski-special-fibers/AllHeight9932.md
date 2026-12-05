# All positive square inputs on Sadowski's rank-five fiber at t = 9932

For (a,b,c) = (1,119191,1183924204), the complete list of positive integers x for which (1+x)(1+bx)(1+cx) is a square is

    9932, 18704, 39729, 189881, 222743219182025507229956.

Christopher Sadowski's family gives all five displayed inputs, as recorded by Andrej Dujella on MathOverflow (https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square). This calculation establishes completeness on this particular fiber. The general six-input question is open.

## Rank, index and initial height

Put A=bc, X=Ax, Y=Ay, where y is an integral square root. Then Y²=(X+A)(X+b)(X+c). The five independent rational generators in rank-five-certificate.json span a finite-index sublattice of the rank-five Mordell–Weil group, as certified in RankJumps.md. Denote its index modulo torsion by D. Both local counts #E(F₁₃)=16 and #E(F₂₃)=28 hold. Their cross-prime orders and the visible two-torsion force E(Q)_tors to be (Z/2Z)².

Here are conservative constants that avoid a full saturation requirement. The model discriminant is 16 times the square of the product of the three pairwise root differences. Its prime valuations, in ascending order of primes, are

    2:10  3:6  5:2  7:2  11:2  17:2  19:2  29:2  41:2  43:2
    83:2  137:2  271:2  359:2  119191:4  1092181:2.

Each positive valuation is below twelve, so this integral discriminant is minimal everywhere. Its absolute value lies between 10^75 and 10^76, and its radical exceeds 10^30. The Szpiro ratio is therefore less than 3. By Petsche, Theorem 2, every nontorsion point has canonical height greater than 10^−18. We use the normalization ĥ(P) = ½ lim 4^(−k) h(x(2^kP)). In the rank-five Euclidean height lattice the open ball of radius 10^−9/2 embeds modulo the lattice. The covolume is greater than (10^−9/2)^5, since the unit five-ball has volume greater than one.

Write the monic polynomial X³+dX²+eX+f. On reducing a rational abscissa in lowest terms, the quartic duplication polynomials have sums of absolute coefficients bounded by C=10^50 (numerator X⁴−2eX²−8fX+e²−4df, denominator 4(X³+dX²+eX+f)). Thus h(x(2P)) ≤ 4h(x(P))+log C. Telescoping gives ĥ(P) ≤ ½(h(x(P))+log C/3). The five generator numerators and denominators have absolute value <10^30, so their height norms are less than 8. For integral X>0 one has ||P|| < √(log X+40). By Hadamard, D<10^52. Writing DP=Σ mᵢPᵢ modulo torsion, Cramer's rule bounds each |mᵢ| by 8⁴ ||P|| divided by the full lattice covolume, hence by 10^51√(log X+40).

An unconditional initial size estimate comes from Hajdu and Herendi, Theorem 1. Pass to the short equation with x'=9X+3d, y'=27Y, p=81e−27d² and q=729f−243de+54d³. Its polynomial discriminant is 9⁶ times the preceding monic polynomial discriminant, below 4·10^80. The constants of that theorem satisfy c₁<3·10^49, log c₁<120 and c₂<10^66, using |p|<10^30. Its conclusion gives log X ≤ log|x'| < 10^166, so initially |mᵢ|<10^140.

Hajdu–Herendi: https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf
Petsche: https://nyjm.albany.edu/j/2006/12-16.pdf

## Real elliptic logarithms and exact lattice lower bounds

On the unbounded component write u(Z)=R_F(Z+A,Z+b,Z+c). This is the positive integral from Z to infinity of dt/(2√((t+A)(t+b)(t+c))). Both signs represent the two sheets, and the real circle has period ω=2u(−b). For X>0 one has u(X) ≤ 1/√X. The doubled generators lie on the identity component. Let θᵢ=u(x(2Pᵢ))/ω, using nonnegative magnitudes, absorbing signs in mᵢ. Doubling DP kills the torsion. For some integer k,

    |k+Σ mᵢθᵢ| = 2D u(X)/ω ≤ 2D/(ω√X).

The lifted equality follows by choosing the integer k to realize the congruence with 2D u(X). A point with X>0 has infinite order, so the coefficient vector is nonzero. The interval verifier also proves ω>10^−12.

For C=10^s use integer weights wᵢ=floor(Cθᵢ). The lattice consists of vectors (m₁,…,m₅,Ck+Σmᵢwᵢ). If |mᵢ|≤H and |k+Σmᵢθᵢ|<H/C then this nonzero vector has squared norm <41H². Each recorded unimodular change of basis instead gives all six squared Gram–Schmidt lengths >41H², checked by consecutive leading Gram determinants in exact integer arithmetic. A nonzero lattice vector has norm at least the minimum Gram–Schmidt length, by its last nonzero integer basis coefficient. Consequently X ≤ (2DC/(ωH))².

1. With s=865 and H=10^140 the bound gives X<10^1580. The height estimate then gives |mᵢ|<10^55.
2. With s=345 and H=10^55 it gives X<10^710. As A>1, x<10^710.

The complete generalized-Pell enumeration in pell-projection-9932-1000.json covers x≤10^1000 and gives precisely the five inputs above. Its proof and replay are in RankJumps.md, PairedPell.md, project_fiber.py, fast_project.py and w10_follow.py. Both heights and all comparisons above use natural logarithms unless an explicit power of ten appears.

## Replay

Run node archimedean_9932.mjs to regenerate the integer lattice certificates from scratch. The floating LLL steps choose candidate unimodular basis changes. All certified floors, determinants and final length inequalities are checked separately using directed integer bounds. The R_F calculation uses Carlson's duplication identity 19.26.18, followed by a positive power series at the maximum of the three ball endpoints. If δ is the maximum relative deviation from that center and terms through N are retained, the omitted dimensionless contribution is at most 8(N+3)²δ^(N+1) for δ≤½. This follows by bounding the nth coefficient by binomial(n+2,2)δⁿ. The antiderivative contributes the additional divisor 2n+1 in the retained terms. The center and the square roots are rounded outwards throughout.

An independent Python verifier uses FLINT/Arb's Carlson integral and exact determinants for the stored certificates. Run python check_archimedean_9932.py with python-flint installed. The height and rank inputs and finite Pell search are separate replay steps.

Carlson's identity: https://dlmf.nist.gov/19.26.E18
