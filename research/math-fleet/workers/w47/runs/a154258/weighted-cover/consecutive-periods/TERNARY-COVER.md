# Two unbounded Fibonacci period towers can coexist without covering the A154258 grid

For any finite list of odd characteristics p of true Fibonacci period T_p=2·3^j, forbid one arbitrary residue of F_s+F_t² per characteristic. Restrict to even indices s=2i,t=2k. On **each** of the nine frames (i mod 3,k mod 3), the fraction escaping every prescribed residue is at least

    959971429 / 6198845922 > 0.1548.

This positive fraction is independent of every exponent, the number and sizes of the primes, and the residues. Every list with normalized periods T_p/gcd(T_p,6) all powers of 3 belongs to this family. The list may be combined with an entirely separate system of arbitrary characteristics with normalized periods powers of 2. Even when both towers have unbounded exponents, the union cannot cover either admissible input parity. After fixing (i mod 3,k mod 3), the remaining phase variables for the first family depend only on powers of 3 and those for the second only on powers of 2. The Chinese remainder theorem makes these events independent on each fixed frame. Multiply the ternary lower bound by the normalized dyadic lower bound averaged over the four admissible frames of each parity. The same conditional combination works for any already-proved second family whose normalized periods are prime to 3 and which has a positive aggregate bound. In particular, a cover whose normalized joint period is 2,3-smooth requires at least one individual normalized period divisible by 6.

## Characteristics of period 2·3^j

For h=3^j and j≥1, the new characteristics divide B_j=L_(h/3)^2+3. Indeed for odd m, L_(3m)=L_m(L_m²+3), and the companion matrix A satisfies A^(2m)−I=L_m A^m. Thus the state gcd at 2m is L_m, since A is unimodular. The previous factors are coprime to the new factor (L_(h/3) is not divisible by 3). Discard p=2. The determinant −1 forces true periods to be even. There is no odd characteristic of period 2. Neither p=3 nor p=5 occurs. Every characteristic in the jth layer is 1 mod 2h: in the nonsplit case Frobenius exchanges the Binet roots, and α^(p+1)=−1 would force 4 to divide the order of α, although its order divides 2h. In the split case both eigenvalue orders divide p−1 and their lcm is exactly 2h. This proves the progression restriction used in the exhaustive small-prime checks.

## Per-characteristic bound on a single frame

On even indices put x=α^(2i) and y=α^(4k), where α is either Binet root. Binet gives an equation b(x−x^−1)+y+y^−1=c with b²=5. On a fixed mod-3 frame x,y independently range over translates of the subgroup of order m=h/3. Here α² has order h, and h is odd. The proportion in one fibre is at most

    min(2/m, max(3·cuberoot(32)·m^(−4/3),48/p)).

The fibre bound 2/m follows by fixing y. For the second bound, use the arbitrary-order torsion estimate of Corvaja–Zannier on the bidegree (2,2) curve as in DYADIC-COVER.md, absorbing the two coset representatives into its coefficients. The quadratic in y is geometrically irreducible: the two disjoint quadratic factors in x of its discriminant could both have a double zero only if c=0 and 4(1+b²)=0, which is excluded in these characteristics. The Newton polygon is two-dimensional, so the curve is not a translate of a one-dimensional subtorus. The smooth projective model has genus at most one, coordinate degrees at most two, and at most eight zeros and poles. These give the constants above. See Corvaja and Zannier, JEMS 15 (2013), Corollary 2, https://doi.org/10.4171/JEMS/409.

## Complete finite base and infinite remainder

For j=1…8 the exact integer program divides out every new prime at most its printed cutoff Q_j and bounds the count of remaining primes by the integer part of log_(Q_j+1) of the remaining product. For j≤6 the nine residue histograms for each known prime are calculated exactly. At j=7,8 we use the per-characteristic bound. All arithmetic upper bounds use 3·cuberoot(32)<10 and floor(cuberoot(m)). The largest of the nine total finite costs is 3837733127/6198845922.

For j≥9 write N_j for the number of new odd characteristics. Since h/3 is odd, L_(h/3)<φ^(h/3). The exact inequality φ^10=55φ+34<128 implies log₂ B_j≤1+7h/15≤h/2. Each prime is >2h>2^(3j/2), so N_j≤h/(3j). Listing them in increasing order, p_i≥2hi+1. On any frame the total probability lost in layer j is bounded by

    10·(h/3)^(−4/3)·N_j + (24/h)·(1+log N_j),

taking a zero contribution when N_j=0. Use 3^(4/3)<13/3, 3^(−1/3)<7/10 and log N_j≤(3/2)j. Summation for j≥9 bounds the two tails by exactly 1300/6561 and 61/2187. Subtracting both from one minus the largest finite cost gives the stated fraction. The pure-ternary primitive products additionally give ∑_p 1/p<∞ by the same harmonic bound.

## Actual representations

Let M be a fixed modulus whose odd prime factors have normalized periods powers of two or powers of three. For each residue a mod M choose one admissible surviving pair of the appropriate parity. It can be taken above any fixed index threshold by joint periodicity. Its shift b satisfies gcd(a−b,2M)=1 after choosing the input parity (using the desired lift when M is odd). Dirichlet then gives infinitely many odd primes P and actual A154258 inputs n=P+b in that class. The result rules out this entire family of local covering-system counterexamples. A154258 still asks for a representation at every individual input.
