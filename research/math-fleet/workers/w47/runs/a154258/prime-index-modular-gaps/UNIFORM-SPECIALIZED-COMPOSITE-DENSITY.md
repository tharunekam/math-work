# Uniform composite-pair density for every target of the form F_(12k)+F_b²

Let k,b be arbitrary nonnegative integers and put m=max(12k,2b). Uniformly as m→∞, at least

    150,776/313,600 − o(1) = 48.07908163265…% − o(1)

of all index pairs with positive odd residual F_(12k)+F_b²−F_s−F_t² yield a composite residual. The fraction is taken over index pairs s,t≥0, or equivalently up to o(1) over s≥0,t≥2. Both k and b may vary with m. Eight explicit small primes suffice. This is a lower bound on composite candidates; it does not impose any primality condition on the remaining pairs.

Take the eight primes 3,5,7,11,13,29,41,71. Their Fibonacci periods are 8,20,16,10,28,14,40,70 respectively, with least common multiple T=560 and product M=1,267,551,285. There are only 11,308 possible target residues modulo M because k may be reduced modulo 140 and b modulo 560. For each such attainable r, the verifier counts the 560² pairs with gcd(r−F_s−F_t²,M)=1 by exact inclusion-exclusion over the 256 squarefree divisors of M. For a divisor d it convolves the two finite frequency tables for F_s and F_t² modulo d using the least common multiple of the relevant periods. Scaling by the squared period ratio gives the corresponding count in the full T×T square.

The largest individual survivor count is 162,824, attained only at r=1,086,607,894 (for instance k≡10 mod140,b≡14 mod560). Hence every target has at least 313,600−162,824=150,776 disqualified pairs per period. The smallest survivor count is 91,172 at r=1,199,149,392, attained for instance at k≡62 mod140,b≡56 mod560. Both endpoints are independently recomputed by direct Euclidean gcd of all 313,600 actual residue pairs. The odd-input condition depends only on s,t mod3, and 560 is coprime to 3. It therefore does not change any of these proportions in full periods of length 1680.

To pass to the entire admissible domain uniformly when both k and b vary, use F_(2j+1)=F_(j+1)²+F_j² and, for j≥2, F_(2j−3)=F_(j−1)²+F_(j−2)²≤F_j². Hence for large m

    F_(m−3) ≤ F_(12k)+F_b² ≤ F_(m+2).

All pairs 0≤s≤m−6, 0≤t≤m/2−3 give F_s+F_t²≤F_(m−6)+F_(m−5)=F_(m−4)<n. Conversely every positive-residual pair has s≤m+2 and t≤m/2+3, since t≥m/2+4 implies F_t²≥F_(2t−3)≥F_(m+5)>n. The two bounding boxes differ by only O(m) pairs; the number of odd-residual pairs in either is of order m². Each admissible periodic residue class has its expected asymptotic count with O_T(m) error. The at most eight actual prime values equal to excluded factors account for O(m) index pairs altogether by fixing t and using the strict growth of F_s from s=2. This proves the uniform lower bound on genuine compositeness.
