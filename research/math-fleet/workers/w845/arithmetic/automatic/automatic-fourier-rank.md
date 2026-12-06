# A base-dependent lower bound on the kernel rank of every flat target

Let p(n) be the parity of the ordinary number of partitions of n into parts 1 through 9. The 0/1 sequence p has period T=10080. A flat signed product has integer coefficient sequence c(n)∈{−1,0,1} and c(n)²=p(n) at every n. Fix an integer base b≥2. The b-kernel consists of the sequences n↦c(bᵉn+j), where e≥0 and 0≤j<bᵉ. Let r be the dimension of its rational span, allowing an infinite value.

Every element of the b-kernel of p is the pointwise square of an element of the b-kernel of c. If the latter lies in an r-dimensional space with basis f₁,…,fᵣ, these squares lie in the span of fᵢfⱼ for i≤j. Consequently

    rank_b(p) ≤ r(r+1)/2.

Let S be the Fourier support of p on ℤ/Tℤ. For any e such that m=bᵉ≥T, the kernel of p contains all functions n↦p(mn+j), 0≤j<T. Their complex span has dimension |mS|: expand p in characters, then apply Fourier inversion with respect to j to isolate each of the nonzero frequency terms. Frequencies s,t coincide after dilation precisely when m(s−t)≡0 mod T. These sequences have rational entries and finite common period, so the rational and complex ranks agree. We obtain

    r(r+1)/2 ≥ |mS| ≥ ceil(|S|/gcd(m,T)).

The parent W845 Fourier analysis established |S|=9765. The separate executable here reproduces it exactly. For each d|T, let Aᵣ count the ones of p in residue r mod d. Character orthogonality gives d∑Aᵣ² as the sum of squared Fourier magnitudes over characters of order dividing d. Subtract the primitive energies for proper divisors to obtain the primitive order-d energy. The coefficients of p are rational, so vanishing at one primitive d-th root implies vanishing at all by cyclotomic conjugacy. The only missing orders are 2,6,10,14,18,30,42,70,90,126,210,630. For g=gcd(m,T), the dilation projects each order d onto the complete class of order d/gcd(d,g). Summing Euler's totient over the distinct projected orders gives |mS| exactly.

For gcd(b,T)=1 this gives r≥140, covering nonrational sequences as well. Let h be the product of the full prime-power factors of T whose primes divide b. For sufficiently large e, gcd(bᵉ,T)=h. The exact projected supports for h=1,5,7,9 have respective sizes 9765,1953,1395,1085, and give rank bounds 140,62,53,47. Taking the first e with bᵉ≥T can be stronger: every divisor g≤9 gives rank strictly greater than 45.

For level-stationary independent signed digits in the same base, each of the nine rows satisfies a_k(bn+j)=η_{k,j}a_k(n). There is one joint digit state. With W=1+⋯+9=45, grouping residues yields 45 carry coordinates c(n),c(n−1),…,c(n−44), with negative terms zero. Their span contains every b-kernel element of the product, so r≤45. The lower bound excludes *every* such signing in each base for which some bᵉ≥T has gcd(bᵉ,T)≤9. In particular, it excludes all odd bases divisible by at most one of 3,5,7. It assumes neither periodicity nor rationality of the signed product. For finite signed machines with J reachable joint states, the same argument gives r≤45J. In bases coprime to T a flat construction consequently requires at least four joint states.

These conclusions concern the unshifted coefficient series. The original factor X⁹ only adds nine leading zeroes. No constraint on the base or the number of digit states is imposed by the original problem.
