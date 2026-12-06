# Every conductor dividing 2q·3^J leaves a positive density of compatible indices

**Theorem.** Let q be any prime and J≥0. For every odd prime p write T_p for the period of the Fibonacci pair modulo p and d_p=T_p/gcd(T_p,6). Choose arbitrary residues r_p at any or all p with d_p | 2q·3^J. For either input parity, more than 59/10000 of the admissible index pairs avoid every equality F_s+F_t²=r_p modulo p. This is uniform in q, J, the number of assigned characteristics, and their residues.

The probability is uniform on admissible pairs (s,t) modulo six times a common normalized period, with the shift opposite in parity to the input and at least one of F_s,F_t odd. Its 16 modulo-six phase cells comprise four choices of (s mod 2,t mod 2), each containing four admissible modulo-six pairs. Indices greater than one represent every cell. For q=2 the earlier 4·3^J result (../weight12-ternary-four/SPARSE-EXTENSION.md, empty additional-prime set) gives more than 4.1432% on the even–even quarter alone. This is more than 1.0358% on the sixteen cells. For q=3 the regular 2·3^J bound below applies with exponent J+1. For q=5 use ../ten-ternary-tower/THEOREM.md.

## Lower bound for the regular periods

At normalized conductor 2·3⁹ use the subperiod K=54 for all sixteen admissible phase cells. The exact small-prime histogram search and all remaining known and unresolved W12 prime-period groups are reproduced in check-low-cores.mjs from the archived primality, cutoff and period inventories. At every small-residue branch the remaining point count minus the sum of maximal class counts is an assignment-independent lower bound. Residues not at risk of reaching the target are individually certified by that inequality. All four index-parity sheets share the same prime residues. This leaves at least 13011753318/24794911296 for even and 14058112290/24794911296 for odd inputs. All higher regular periods together remove at most 30774088320338620953867/2^80, by summing the b=1,2 rows (and even the entire geometric remainder) of the 10·3^J certificate. Thus the regular background alone admits over 49.93% even and 54.15% odd. For q=7,11,13,17,19,23 an alternative joint base includes all periods dividing 2q·3^E, with E=8,6,5,3,2,0, respectively, in addition to the regular base. Both finite catalogs belong to the W12 divisor closure. The checker recomputes each joint low grid and subtracts each outside characteristic exactly once.

## The extra true periods and the curve bound

For q≥7 write T=2h for a mixed true period. Then h=a·q·3^k with a=1 or 2, k≥0. For k=0 its normalized period is h. For k≥1 it is h/3. Consequently a joint base through normalized ternary exponent E already includes k≤E+1. Every higher normalized order of the specified conductor occurs among these h.

Put g=gcd(h,2), C³=864g². On any index-parity sheet the hit fraction on the unrestricted h² grid is at most min(2/h,max(C h^(−4/3),48/p)), by the degree-two bound and Corvaja–Zannier, Corollary 2. Its hypotheses, including geometric irreducibility for all four choices of the two index parities, are verified in ../weight12-threshold/ALL-INDEX-PARITIES.md and ../weight12-ternary-four/THEOREM.md. In this mixed range p is neither 3 nor 5. Multiply by 9/4 for the restriction to admissible phases if k≥1. If k=0 the normalized period is coprime to 3 and CRT gives factor one. The same upper bound applies to the sixteen-cell union.

The product of all distinct primes of order T is below 2φ^e. For k=0 take e=h for odd h and h/2 for even h. In the odd case these primes divide L_h and in the even case they divide F_(h/2). For k≥1 take e=2h/3 for odd h and h/3 for even h, using the ratios L_h/L_(h/3) and F_(h/2)/F_(h/6) proved in the 10·3^J certificate. Thus the number of such primes above L>1 is at most floor((10+7e)/(10 floor(log₂ L))). This uses φ¹⁰<2⁷. In the split case p=1 mod 2h. In the nonsplit case the Frobenius conjugates give α^(p+1)=−1. When h is odd this is impossible because p+1 is even and α² has odd order h. When h is even, α² has order h, so α has order 2h and α^h=−1. Hence p+1=(2i−1)h for some i≥1.

## A single bound for every q≥1100

For each a,k fix H=a·1100·3^k. Actual h≥H. With X=C h^(−4/3), the load at one prime is at most X plus max(0,A/h−X), where its position i in a possible Frobenius progression permits A=min(2,24/i) in the split case, or A=min(2,48/(2i−1−1/H)) in the nonsplit even-h case. Using every possible progression position only increases the sum.

The geometric nX term is bounded at H by
```
(10+7e(H)) · ceil_cuberoot(864g²H²) / (10 floor(log₂(H−1)) H²).
```
Indeed e(h) is linear in h within each class and (10/h+7e(h)/h)h^(−1/3)/floor(log₂(h−1)) is nonincreasing. For each progression position the excess is at most min(A/H,27A⁴/(256C³)). To verify the quartic bound without numerical optimization, set y=C·h^(−1/3). The identity
```
27A⁴ − 256y³(A−y) = (4y−3A)²(16y²+8Ay+3A²)
```
has a nonnegative right side. Summing this bound through i=1500 and using A≤49/i after that point gives a remaining charge at most 2·27·49⁴/(256·C³·3·1500³) before the phase factor. Here ∑_{i>I}i^(−4)≤1/(3I³). For k≥65 the established coarse group bound 400h^(−1/3) sums to less than 4000/3²¹ over both a. All 130 explicit groups round upward at denominator 2^80. Combined with the geometric tail they remove at most 584728650710339596760096/2^80. This leaves over 1.5643% even and 5.7843% odd for all primes q≥1100.

## The 181 smaller prime values

For each prime 7≤q≤1097, enumerate both a and 0≤k≤14. The basic cut tests every possible modulus in the two Frobenius progressions through L=1000h. Small-prime division only strikes certified composites and preserves the sieving prime itself. The fast Fibonacci-pair recurrence checks the identity at T and its absence at T/r for every prime r|T. Composite moduli may pass these tests and are conservatively counted as additional possible primes. The two implementations produced identical complete records for all 5430 searches: 8139570 progression candidates, 1610061 after sieving and 2291 surviving modulus occurrences. The complete ordered TSV SHA-256 is 8b27d883ad346a3f07e2817280ccd4cee994c53cbc889733bf24efa8e419235b.

Apply the curve or degree bound separately to the listed moduli. Every remaining true prime is >L; use that same cutoff in the count and the reciprocal term. For k=15 through 64 the two progressions give the reciprocal sum ≤(1/(2h)+1/(h−1))H_n, with H_n≤1+(7/10)(1+floor(log₂ n)). Add the geometric and reciprocal terms. Beyond that range use the same geometric remainder as above. All charges are ceilings of rational upper bounds in units of 2^−80.

Twenty-one values required sharper low-period estimates. For them start with G_T=gcd(F_T,F_(T+1)−1) and repeatedly divide out gcds with G_(T/r) for each prime r|T. Exactly the primes of true period T remain: any smaller period dividing T divides T/r for some r. Strip all present listed candidates proved prime by direct trial division. Every remaining prime exceeds L. The exact repeated-product bound (L+1)^u≤R caps their number. If 1<R<(L+1)², R is prime by the same bound. For the smallest normalized periods we enumerate the exact maximum of each recognized residue on all sixteen cells. The old and new bounds may be minimized because both are valid for the same group. Six values (41,47,53,71,73,79) used L=10000h and a larger direct table. The global worst finite case is even q=83, where the lower fraction is 177390836318754141350110159339968/29975208460788827290773320783364096, strictly above 59/10000. Every output inequality is decided by integer cross-multiplication.

## Reproduction

Run `node check-low-cores.mjs` and `node verify-all.mjs --repeat-candidate-sieve` in this directory. The latter reconstructs every finite candidate list, all refined cofactors and exact residue histograms, checks every finite rational bound, regenerates all 130 uniform large-q rows, and verifies global coverage of the prime interval. The C++17 program mixed-ternary-cutoffs.cpp independently produces the complete candidate census; run it with arguments `7 1097 14 1000` for the basic compilation. For each refined q use arguments `q q 14 10000`. The mathematical range here is a restriction on normalized Fibonacci periods. The original unrestricted A154258 assertion remains open.
