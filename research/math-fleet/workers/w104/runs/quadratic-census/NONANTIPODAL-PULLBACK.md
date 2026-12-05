# Arithmetic restrictions on cubic support without an antipodal pair

Let n be even and let a,b,c be distinct bit positions modulo n. Consider an invertible power d=2^a+2^b+2^c of differential uniformity four on GF(2^n). For each choice of pair b,c, put g=gcd(n,b−c). Whenever n/g is even and g≥4, the following condition is necessary.

* If g is odd, then a≡b modulo g.
* If g≡2 modulo four, then a≡b+g/2 modulo g.
* If four divides g, no such exponent is possible.

Indeed the subfield of degree 2g exists. The difference (b−c)/g is odd since it is coprime to the even n/g. The chosen positions therefore become antipodal after restriction modulo 2g. Rotate the third position a to zero. The restricted exponent is exactly 1+2^k(1+2^g) up to Frobenius, with k≡b−a modulo g, even if a bit coincides under projection. The restricted power is a permutation and has differential uniformity at most four. The proof in ANTIPODAL-CUBICS.md excludes all cases other than the indicated ones: interior coprime as well as noncoprime cases have a fiber of at least six except for Bracken–Leander, and the remaining excluded edge cases are nonunits or have a constant subfield derivative. Thus lower uniformity on restriction cannot evade the criterion.

In particular, for n a power of two at least eight, all three bit positions must be distinct modulo four. A repeated class gives a difference with g≥4 a power of two; the divisor 2g of n exists since the bit positions were distinct modulo n. The last clause excludes the exponent. In those dimensions the stronger degree-eight weight bound in BINARY-WEIGHT-OBSTRUCTIONS.md actually excludes all cubic supports, so the pair-gap criterion is redundant there. For every n, odd pairwise gaps for which gcd(n,b−c)≥5 can survive only if their entire gcd divides all the differences. This criterion applies to non-antipodal support in the ambient field.

The smallest exceptional subdegrees admit additional residues. The complete m≤12 direct census in antipodal-census.csv finds that at g=3 the allowed indices are k=0,1; k=2 is excluded by a fiber of ten. At g=2 the permutation case is k=1: it is the inverse orbit on GF(16), with differential uniformity four. At g=1 the only normalization is a Frobenius map on GF(4), of uniformity four. These finite conclusions include the possible bit coincidences on reduction.

The restricted-subfield proof applies to arbitrary ambient exponents with the same residue modulo 2^(2g)−1. A cubic whose pairs all pass the congruences can still fail differential uniformity four. ADJACENT-CUBICS.md gives a separate geometric and elementary test for support containing adjacent bits.
