# A203529, residue counts and the range of possible failures

The first n positive nonprimes form a set A with largest element M. Put t = π(M) = M − n. For an integer modulus q ≥ 2 let Cq count unordered pairs of different members of A whose sum is divisible by q. Write Dq for the sum of floor(j/q) over 0 ≤ j < n. The merged reduction uses Cq ≥ Dq at each prime power as a sufficient condition. Root divisibility needs only the sum over powers at each prime. These statements differ when a deficit at one power can be offset at another.

## Exact complementary-residue calculation

Let h = floor(n/q). Summing blocks of q terms gives Dq = h n − q h(h+1)/2. Assign the amount h a − h(h+1)/2 to each residue bin of occupancy a. Their total is Dq. Two distinct opposite residues of occupancies a and b give ab pairs. Subtracting their two assigned amounts leaves

$$
(a-h)(b-h)+h.
$$

A self-opposite residue of occupancy a instead gives a(a−1)/2 pairs. Its surplus is (a−h)(a−h−1)/2, nonnegative for every integer a. In particular, if all occupancies are at most h+1, each opposite-bin surplus is also nonnegative. When one occupancy is above h and the other below h, the product of their distances from h is at most h in that case.

## Every odd modulus at least π(M) passes at every prefix

Suppose q is odd and q ≥ t. We may assume h ≥ 1 because Dq vanishes otherwise. Since M = n+t < (h+2)q, any residue occurs at most h+2 times before primes are removed. For a pair of opposite residues with both actual occupancies at most h+1, the preceding calculation suffices. If one actual occupancy is h+2, write b for the occupancy of its opposite residue. It suffices to prove b ≥ ceil(h/2), since the pair surplus then equals 2b−h.

The existence of an occupancy h+2 forces floor(M/q) = h+1. Every residue has at least h+1 ambient entries in [1,M]. A progression of this length and odd step alternates parity, and contains at least floor((h+1)/2) = ceil(h/2) even integers. All those integers survive in A unless the progression contains 2. This proves the assertion for every opposite bin other than the residue of 2.

For q ≥ 5, the opposite residue of 2 is q−2, which starts later than 2 in [1,M]. If q−2 has h+2 surviving entries, the residue of 2 has at least h+2 ambient entries. Its progression starts at the even integer 2. It therefore contains at least ceil((h+2)/2) even entries, of which only 2 itself is removed. At least ceil(h/2) survive. For q = 3 the opposite residue 1 could not have h+2 surviving entries: with h ≥ 1 its first three ambient entries are 1, 4, 7, one of which is prime, and it has at most h+2 ambient entries in total. All cases give the required lower bound.

Consequently Cq ≥ Dq for every odd q ≥ π(M). For every odd prime p ≥ π(M), every power of p passes. This proves the whole p-adic valuation inequality for those primes at that n.

## Small primes for sufficiently large n

For a fixed prime power q, write φ = φ(q), and let a_s be the occupancy of residue s. Put z_s = a_s−n/q, whose sum over the q residues is exactly zero. The prime number theorem in arithmetic progressions gives

$$
z_s=t\left(\frac1q-\frac{\mathbf1_{(s,q)=1}}{\varphi(q)}\right)+o(t).
$$

The leading vector is invariant under negation. Twice Cq is the sum of a_s a_{−s} over all residues, minus the number of self-pairs from self-opposite bins. This correction is at most n. Also 2Dq = n²/q + O(n). Centering therefore cancels the linear terms and yields

$$
C_q-D_q=\frac{t^2}{2}\left(\frac1{\varphi(q)}-\frac1q\right)+o(t^2).
$$

The leading coefficient is positive for every prime power. Thus each fixed modulus eventually passes. A simultaneous statement for small primes follows from the classical Siegel–Walfisz theorem. For each fixed B and arbitrary fixed K, it gives the occupancy expansion above with error O(M/(log M)^K) uniformly for q ≤ (log M)^B, after choosing the error exponent in the progression theorem sufficiently large. The noncoprime residues omit at most the single prime dividing q. On these moduli the leading coefficient 1/φ(q)−1/q is at least 1/q². There are at most (log M)^B terms in each covariance sum, so a sufficiently large K makes the total error little-o of this leading term uniformly.

Fix any A>0 and take B=2A+4. Every p ≤ (log M)^A gains a surplus at its first power bounded below by a positive constant times M²/(log M)^(2A+2). All its powers up to (log M)^B pass for sufficiently large M. The denominator contributions from its remaining powers total at most a constant times n²/(log M)^B by summing the geometric series of n²/p^r. The first-power surplus dominates that entire remainder. Hence all primes p ≤ (log M)^A satisfy full p-adic divisibility for sufficiently large n. This asymptotic argument supplies no effective verification threshold here. This step uses the Siegel–Walfisz theorem in its usual uniform form for logarithmic moduli.

## Remaining question

The elementary large-modulus theorem and the asymptotic small-prime theorem leave medium primes at large prefixes, along with the explicit lower ranges of the asymptotic statement. Neither gives the unconditional all-prime all-n result. No finite search or mathematical-software verification was performed for this note.
