# All axis alternatives at one prescribed Fibonacci offset

Let S consist of the eligible shifts F_i+F_j² with i,j≥2 and at least one odd summand. A positive axis distance is a difference of two distinct ordinary Fibonacci numbers or two distinct squared Fibonacci numbers (indices ≥2). Fix h in S which is not itself a Fibonacci square. Among all v in S with v≠h, v≡h (mod 2) and |v−h| an axis distance, all but an effectively computable finite set share an ordinary index or a square index with some representation of h. There is no upper bound on the competing indices in this assertion.

## Proof of the reduction

If v<h enumerate v directly. For v>h write v=F_s+F_t² and v−h=A−B with A>B of the same type. The signed equation F_s+F_t²−A+B=h has four terms, at most three of them squares. In a nondegenerate solution every nonempty partial sum P is nonzero. Attach exponents s or 2t to the corresponding term and order them descending. For the leading k terms use the same Binet algebraic integer U as in 079fe63b13db134f460205bf0e910b403a0fe63e. Then U+U'=5P+C, with C an even integer, |C|≤6. If U=0 then 5P is an even multiple of 5 with magnitude at most 6, forcing P=0. The integral norm is therefore nonzero, and for least prefix exponent e,

    φ^e ≤ k√5 |U|,       |U| ≤ 5|P|+6+k√5 φ^(−e).

Since e≥2, k≤4 and |P|≥1, this gives φ^e≤33k |P|. For a single largest term use the sharper 7 from the cited proof. Backward induction from the smallest exponent gives first exponent bounds 7h, 469h, 92407h and 36500317h for one through four terms: set U_n=33n for n>1, U_k=c_k(1+(n−k)U_{k+1}), c_1=7, c_k=33k otherwise. Consequently in the nondegenerate case each summand of v is at most 36500317h.

For a degenerate solution there is one negative term, so a zero subsum equates A to one or more positive terms. A=B gives zero distance, already excluded. A cancellation with an alternative term of its own type yields a shared coordinate of the remaining representation of h. Eligibility transfers since v and h have the same parity, and the coordinate being replaced keeps its parity. A mixed pair equality between an ordinary Fibonacci number and a Fibonacci square forces both to be 1 by the strict square gaps for t≥3. The residual positive terms sum to h, so the alternative is bounded here.

For an ordinary axis the zero triple A=F_s+B leaves h=F_t², excluded. Each other triple requires one ordinary Fibonacci number equal to another plus a Fibonacci square. Globally the only triples (larger ordinary, smaller ordinary, square index) are (3,2,2), (4,3,2), (5,2,3), by 079fe63b. The remaining positive term equals h, so the bounded enumeration includes them. For a squared axis the triples containing F_s leave h equal to a Fibonacci square. The remaining triple A=F_t²+B is impossible: each smaller square is at most the preceding Fibonacci square and F_a²>2F_(a−1)² for a≥3. The full four-term sum is h>0. This covers all degeneracies.

Enumerate each alternative with both summands ≤36500317h. To recognize ordinary and squared axis distances test all larger indices whose minimum positive gap is at most the distance. A shared-coordinate test uses the unrestricted Fibonacci and square membership of each complementary value, across *all* representations of h. This gives the exact exception set. All potentially relevant ordinary members and gap indices are contained in the list through 12 times the term bound: distances here are <2 times the bound, successive ordinary-to-minimum-gap ratios are ≤3, and a squared Fibonacci number is ≤2 times its minimum gap.

## Count and the exact h=11 classification

For an original representation (i,j), the shared-square line contributes P_i log_φ Y+O_h(1) same-parity alternatives v≤Y, where P_i is 1/3 for F_i even and 2/3 for F_i odd. The shared-ordinary line contributes (P_j/2)log_φ Y+O_h(1). Different parallel lines have finite intersection by growth of the consecutive Fibonacci or square gaps. Opposite types intersect in F_s−F_t²=c for fixed c, which has finitely many solutions by the two strict adjacent Fibonacci gaps tending to infinity on both sides of F_t². Thus summing these coefficients over the distinct original labels gives the count up to O_h(1).

At h=11=F_3+F_4² the only off-line shifts are 5,7,9,35,65. For an odd prime root m with the original offset 11, every admissible odd prime witness at an axis distance, and only such a prime, belongs to the following menu conditional on the displayed integer being prime and ≥3, with the trivial shift v=11 removed:

* m²+2−F_s for s≥2 divisible by 3,
* m²+9−F_t² for t≥2 not divisible by 3,
* m²+6, m²+4, m²+2, m²−24 or m²−54.

There are (4/3)log_φ m+O(1) distinct positive candidates before testing primality. For every sufficiently large prime m in the reduced classes 8,42,43,77 modulo 85 all five exceptional polynomials are composite. Three of them have factor 5, the +4 polynomial has factor 17, and the +2 polynomial has factor 3. These roots have relative density 1/16 among primes by the prime number theorem for arithmetic progressions. For the first obstructed example m=43 even the two shared-coordinate lines have no prime. These are exact restrictions on one original input; the existence of a true prime alternative for every such root is still open.
