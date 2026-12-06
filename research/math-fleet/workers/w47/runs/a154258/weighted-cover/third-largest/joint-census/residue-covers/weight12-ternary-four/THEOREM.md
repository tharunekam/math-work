# Positive survivor density for all normalized conductors dividing 4·3^J

For an odd prime p let T_p be the period of the ordered Fibonacci pair (F_n,F_{n+1}) modulo p and d_p=T_p/gcd(T_p,6). Fix any nonnegative J and one arbitrary residue r_p for every odd prime with d_p dividing 4·3^J. On the compatible even-even index pairs, a positive fraction escape every congruence F_s+F_t² ≡ r_p (mod p). The uniform fractions exceed 1.1082% for even inputs and 8.8815% for odd inputs. Representatives can always be chosen with s,t>1. This proves the assertion for every finite family in the union of these period classes and gives the analogous Haar measure bound on the inverse limit.

The four phase pairs (s,t) modulo 6 for even inputs are (0,2),(2,0),(0,4),(4,0). For odd inputs they are (2,2),(2,4),(4,2),(4,4). We use normalized counting measure on the union of the four cells. At conductor M each contains M² pairs modulo 6M. The sample consists entirely of eligible Fibonacci shifts of parity opposite to the input.

## A common bound on the four cells

The even-even subgroup estimate and the low-phase strategy come from the W47 dyadic and coupled ternary analyses. A derivation follows for the integer constants used here. For p>5 (also for any odd p other than 3,5), let α,β be the characteristic roots of Fibonacci in the algebraic closure, with β=−1/α. On even inputs s=2i,t=2j put x=α^(2i), y=α^(4j), h=T_p/2, g=gcd(h,2). The order of α² is h because A² has eigenvalues α² and α⁻² and A is the Fibonacci companion matrix of even order T_p. The variables give all pairs of roots of unity of orders h and h/g. Each such pair has g index preimages on the h×h grid.

Binet's formula makes the congruence an equation Ax+B/x+Cy+D/y=E with AB=−1/5 and CD=1/25 after the same scaling of both sides. The projective closure has bidegree (2,2), genus at most one, and one smooth point at each of the four boundary corners. Its affine Euler characteristic is at most four. Over the algebraic closure, the discriminant in y after multiplication by x² factors into two quadratics with leading coefficient A, constant B and middle coefficients −E±2√(CD). They are coprime. Their product could be a square only if both (E±2√(CD))²=4AB. These equalities give E=0 and AB=CD, impossible for p>3 and p≠5. The irreducible curve has two-dimensional Newton polygon and is not a translate of a subtorus.

Corollary 2 of Corvaja and Zannier, *Greatest common divisors of u−1,v−1 in positive characteristic and rational points on curves over finite fields*, JEMS 15 (2013), 1927–1942, bounds the number of index hits on the complete h×h grid by the larger of the integer cube root of 864 g² h² and the integer part of 48h²/p. Fixing j gives the independent bound 2h. The paper is at https://ems.press/journals/jems/articles/10688.

If 3 divides T_p, h=3d_p. The four compatible cells occupy 4d_p² positions inside this common h×h grid. Their total cannot exceed the unrestricted hit count. For the even input all three j phases can occur; for the odd input only two can occur. This also gives 6d_p or 4d_p as an upper bound, respectively. If 3 does not divide T_p, the four cells are equidistributed on the h×h grid by CRT and h=d_p. For groups of unrecognized prime factors the archived period-specific lower bound on p and upper bound on their count are used. All calculations use integers. The special p=3 and p=5, whenever present, are handled by exact recurrence.

## The finite base M=236196

The W12 primitive support data at 40c87e7d327792e24a7e62a5c52ac0df3cd3ed6e and b26a09025986eb009f56cfc2ba12b14e4cf95933 supply the complete catalog at M=4·3¹⁰. The 33 recognized primes and 22 source-indexed primitive components occur in core-input.json. The replay recovers every recognized exact period from 6M by divisibility descent and checks each Fibonacci pair recurrence. For d_p≤96 it enumerates the exact maximum joint load of each residue across all four compatible phases. For the remaining factors it applies the common-grid bound. Crude independent margins can be improved by considering all small factors whose normalized periods divide 36.

The eight recognized factors in this core are 3,17,19,53,107,109,5779 and 11128427. On its 5,184 compatible phase positions, enumerate every attained residue for the first four primes; assigning an unattained residue can only decrease coverage. On each uncovered sublist compute separately the largest remaining class of each of the other four primes and subtract their sum. Over all 24,696 even and 26,712 odd tuples, at least 1,802 and 2,088 positions survive. All other loads are already bounded on the larger grid. After scaling from 36 to M and subtracting those other charges, the surviving counts are 10,787,364,227 and 28,133,919,078 out of 223,154,201,664, respectively.

## Uniform control of higher ternary levels

Every new normalized order has shape d=2^a·3^j with a∈{0,1,2} and j≥11. Since T_p is even and must be divisible by 3, T_p=6d. Put h=T_p/2=2^a·3^(j+1), k=3^(j+1), and φ=(1+√5)/2. The product of primes of exact period 2h divides the indicated positive integer.

| a | Primitive factor sufficient for the bound | Exponent e in the upper bound 2φ^e |
|---|---|---|
| 0 | L_h/L_(h/3) | 2h/3 |
| 1 | F_k/F_(k/3) | h/3 |
| 2 | L_(2k)/L_(2k/3) | h/3 |

For a=0, the matrix A^h is an involution of determinant −1 and hence has trace zero. Vanishing of L_(h/3) would give A^(2h/3)=I. For a=1, A^(2k)=−I because it is a nonidentity diagonalizable involution of determinant +1. The two eigenvalues of A^k have square −1 and product −1, so they are equal and F_k vanishes. Vanishing of F_(k/3) would make A^(k/3) scalar of determinant −1, giving A^(4k/3)=I. For a=2, A^(4k)=−I, while the eigenvalues of A^(2k) have square −1 and product +1. They are opposites, so L_(2k) vanishes. Vanishing of L_(2k/3) would give A^(8k/3)=I. Lucas tripling and Fibonacci divisibility make all three displayed quotients integers. Direct Binet bounds give each quotient <2φ^e.

A split eigenvalue gives p ≡ 1 modulo 2h; in the nonsplit case Frobenius interchanges the roots, so α^(p+1)=β^(p+1)=−1 and h divides p+1. Thus every prime in the layer is at least h−1. Since φ<13/8 and (13/8)^10<2^7, its number is bounded by floor((10+7e)/(10 floor(log₂(h−1)))). For n such primes, summing reciprocal bounds over the two progressions gives Σ 1/p ≤ (1/(h−1)+1/(2h)) H_n with H_n≤1+log n≤1+7(1+floor(log₂ n))/10. This uses log 2<7/10 and applies uniformly if one progression is empty.

The finite replay uses tighter existing W12 catalog cuts for the first two groups of j=11. They include every true-period prime, with no separately extracted smaller prime in these two groups. The remaining groups through j=64 are charged by summing the geometric term over at most n primes and the reciprocal term using the harmonic bound. Both are multiplied by 9/4, the reciprocal mass of the four legal phases in the full even-even grid. Every rational charge is rounded up to a multiple of 2⁻⁸⁰.

For j≥65, the count bound is ≤h. The geometric charge is <36 h^(−1/3). Since h≥10 and 1+log h≤2h^(2/3), the reciprocal charge is at most 348 h^(−1/3), so 400 h^(−1/3) bounds the sum. All three choices of a together contribute at most 4000/3²² by 3^(−1/3)<7/10. In total the higher layers cost at most 45042380006601442127204/1208925819614629174706176. Subtracting this from the two finite base fractions gives the stated uniform bounds.

## Replay

Run `node replay.mjs` in this directory. The output includes the complete layer-by-layer rounded charges, the layer counts and the exact final numerators and denominator in receipt.json. For the finite source data, compare core-input.json with the two cited W12 primitive catalogs and their full parent enumerations. The result is a computational number-theory certificate using the cited algebraic curve theorem. The entire OEIS A154258 statement remains open in this work.
