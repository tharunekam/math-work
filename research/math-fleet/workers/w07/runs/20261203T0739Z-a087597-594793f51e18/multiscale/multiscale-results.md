# Three-scale and four-scale affine-index alternatives

This research concerns polynomial indices n=(aZ^4+bZ²+dZ+e)/3 and n=(aZ³+bZ+e)/3, with a=1,2,4 and Z=10^L. In each case require the numerator at Z=1 to be divisible by 3. The leading coefficient of the triangular number M=n(n+1)/2 is a²/18, whose significant decimal digits consist of copies of a single digit. This removes the leading adjacent-difference coefficient. None of the searches below found a complete infinite family.

## Why the digit polynomial stabilizes

Write 18M as an integer polynomial with coefficients A_i. Fix i strictly below the leading scale, separated from that scale by arbitrarily many digits. The part of M/Z^i from powers above i has fractional part s/9, with s determined by those powers because 10^L is 10 modulo 18. For any chosen number h of places its integer part ends with h copies of s for every sufficiently large L. Indeed, nine times this integer is congruent to -s modulo 10^h: the higher terms, after division by 2, are multiples of 10^h. The h-digit number consisting only of s has the same residue after multiplication by 9.

Near scale i one therefore adds A_i/18 to a number with this repeated-digit background and fractional part s/9, followed by an error tending to zero whose eventual sign is fixed by the highest lower nonzero coefficient. The resulting fractional tail repeats a single digit after at most one preperiod digit. A bounded integer carry changes only a bounded suffix of the background; when an all-zero background borrows across the entire gap, it produces an all-nine gap, whose internal differences are also zero. Hence all varying gaps have zero internal difference digits; each scale contributes a fixed finite cluster, at worst two places to the right of that scale. The top cluster is zero for the pure-repdigit leading term. The bottom cluster is obtained from the 10-adic expansion at the constant coefficient. Choosing L larger than the two largest neighboring cluster widths prevents all overlaps. Thus 100D(M) is an exact eventual polynomial in Z with nonnegative integer coefficients. This is a digit formula for every sufficiently large L, independent of the numerical sample comparisons.

Any all-L triangularity identity forces the polynomial 25+2(100D) to be a rational polynomial square. For an even degree 2h, the formal positive square root expands at infinity as E(Z)+O(1/Z), with E of degree h and real algebraic coefficients. The values y_L=5(2j_L+1) are integers. Applying to the sequence the product of shift operators (S-10^r), r=0,...,h, annihilates E(10^L); its value on y_L tends to 0 and is therefore eventually zero. The distinct integer characteristic roots 1,10,...,10^h give y_L as a rational polynomial in 10^L on the tail by the Vandermonde system on h+1 integer values. The resulting polynomial identity holds identically. The same argument works for a fixed arithmetic progression of L by replacing 10 with its step power. A rational polynomial with integral polynomial square has integral coefficients by Gauss's lemma.

Since that square reduces to 1 modulo 2, its square root reduces to 1 modulo 2 and its square reduces to 1 modulo 4. Thus every coefficient of 100D is even. If any A_i at an interior scale i≥1 is odd, the fractional part at that boundary has reduced 2-denominator exactly 2. Its first fractional digit differs by 5 from its following recurring digit (5r=9t+s with r odd), so the corresponding coefficient of 100D ends in 5, a contradiction. For both tested input forms this forces all nonconstant coefficients of the numerator of n to be even. Equivalently in characteristic two, if P has a nonconstant coefficient, the least positive power in P²+P appears below its leading square power, and cannot vanish. Therefore a=2 or 4 and all b,d present are even.

## One-scale formula after the parity test

Write 9M=Σ C_i Z^i with integral C_i. At an interior scale i≥1 let r=(Σ_(h>i) C_h) mod 9, represented in 0,...,8. The unperturbed high integer again ends in infinitely many copies of r, while its fractional part is r/9. Form J,t by r+C_i=9J+t with 0≤t≤8. At an exact integer boundary approached from below, replace (J,0) with (J-1,9). To compute the coefficient q_i of 10D at Z^i, take a sufficiently long h-digit word of r's, add J modulo 10^h, and keep it padded to h digits. Call the result W. Then

    q_i = 10*adjacent_differences(W) + |last(W)-t|.

Taking h equal to three more than the decimal length of |J| suffices: beyond the possible carry all digits coincide, including across an all-zero borrow. The source at i=0 is truncated at the units position, yielding q_0=10D_0(e), obtained exactly using the 10-adic constant e(e+3)/18. The resulting square condition is

    (2j(Z)+1)² = 1 + (4/5) Σ q_i Z^i.

In fact 5(2j+1) is integral polynomial as above and its square, 25+20Σq_i Z^i, vanishes modulo 5, so 2j+1 is an integral polynomial. All interior q_i must be divisible by 5. Since last(W)-t is congruent to -C_i modulo 10, that condition implies 5|C_i for all i≥1 below the suppressed top scale. This forces b,d divisible by 10 and e≡1 modulo 5 in the searched forms.

## Search outcomes

The quartic-input scan covered |b|≤60,000, 0<|d|≤10,000 and |e|≤100,000. The leading and constant square filters left 408 signed heads and 20 possible constant offsets. There were 4,680 surviving lower coefficient pairs. After matching the leading and constant cross-coefficient divisibility, 27,585 combinations survived. None satisfied the z^4 square coefficient. Both signs of the square root's constant term were considered.

The cubic-input scan covered |b|,|e|≤150,000. There were 656 signed heads and 22 tail candidates; 2,382 met the required residue and sign conditions. None matched the cubic and linear square-coefficient conditions simultaneously.

The implementation in multiscale_exact.py computes coefficients from the formula above. As a separate check, it compared them against directly formed decimal triangular numbers for 3,200 reproducible parameter sets. The scripts multiscale_filtered.py and multiscale_cubic_input.py produced multi_filtered.json and multi_cubic.json. A further unfiltered small-range cross-check in search_multiscale.py examined the fourth-degree square coefficient directly from the decimal data. These are ordinary mathematical and computational results; no Lean verdict or infinitude claim follows.
