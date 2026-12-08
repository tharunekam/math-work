# Conditional weighted Fibonacci wheel (generation 25, 2026-12-08)

**New result.** For even positive modulus M and residue R, put A(M,R) = { t >= 1 : there exists s >= 2 with gcd(R-F_s-C_t,M)=1 }. If R is odd and M has at most 20 distinct odd prime factors, or R is even and M has at most 28 distinct odd prime factors, A(M,R) is infinite. Thus finite A requires at least 21 or 29 odd primes respectively, improving the generation 21 bounds of 19 and 28. This is a restricted progression result, not the universal registered positivity theorem or a counterexample.

## Conditional certificate and proof

We retain the generation 21 Cassini, weighted marginal, and complete short-period prime inventory argument (../generation21-weighted-wheel/README.md). Its nonnegative weights were previously required to work simultaneously for every choice of wheel primes and residue R. Here we choose a weight distribution after knowing whether 3 divides M, and, when it does, the value R mod 3. In some cases we further distinguish whether 5 divides M and its residue. The certificate uses -1 for a prime absent from the modulus. These cases are exhaustive and disjoint, with 14 leaves for odd R and 9 for even R.

For a leaf, let D be the forced-present primes and E the forced-absent primes, among {3,5}. Every prime p in D has specified target residue a_p. Let W>0 be the sum of the nonnegative integer weights w_r, supported on the opposite Fibonacci parity to R (r divisible by 3 for odd R, not divisible by 3 for even R). The period m is a multiple of 6. On the common index period of m and all wheel prime periods, sample with probability proportional to w_(s mod m). For an odd prime with Fibonacci pair period P, put d=gcd(P,m) and H_d(j)=sum_(r congruent j mod d) w_r. The exact hit probability for F_s=a mod p is

    V_p(a) = d/(P W) * sum_(0<=i<P, F_i=a mod p) H_d(i mod d).

This follows by equal multiplicity of each compatible pair of residues in the common period. For listed primes outside D and E define U_p=max_a V_p(a). For every unlisted prime with period P>180 the generation 21 Cassini bound applies: the polynomial for the next Fibonacci value given the current value and parity has degree two, so at most two indices of each parity in a pair period hit a given value. If L_d is the least P>180 with gcd(P,m)=d, then

    B = max_(even d|m) 2d*(max_(j even) H_d(j)+max_(j odd) H_d(j))/(L_d W)

is a common upper bound for every unlisted odd prime. Completeness of the 123 listed primes is verified anew from integer gcd(F_i,F_(i+1)-1) for i<=180 and the pinned recursive Lucas certificates, with exhaustive exact division.

For any actual prime set S with |S|<=k, in the selected leaf the expected total number of hits is bounded by

    sum_(p in D) V_p(a_p)
      + sum of largest (k-|D|) entries in
        {U_p : listed p outside D and E} union {k copies of B}.

Indeed, D is definitely present, E is absent, and every other actual prime either has its own distinct listed entry or is bounded by a tail copy. The missing entries for |S|<k can be filled with nonnegative upper bounds. Conditioning on the actual residues is essential: this is not a joint CRT independence assumption. The sample distribution can depend on the selected leaf, and no weight must serve different leaves simultaneously.

The exact rational upper bounds in all leaves are strictly less than three; the largest bounds are 4289288/1431573 for odd R with k=20 and 1624928417/542074104 for even R with k=28. Hence some index has at most two odd-prime hits. Translate the index by the common period to obtain an allowed index s>=2. The Fibonacci value has opposite parity to R. Apply the earlier zero-, one- or two-odd-coordinate Catalan support theorem (../SINGLE-COORDINATE.md and ../TWO-ODD-COORDINATES.md, the latter independently reviewed) to make arbitrarily large even Catalans units at the hit primes and zero at the remaining odd primes of M. This makes R-F_s-C_t coprime to M, including prime powers. Therefore A is infinite. The generation 20 progression density theorem then applies; neither this result nor that theorem proves universal positivity.

## Reproduction

The pinned generation 21 prime certificate remains unchanged. In this directory run ordinary Python 3 (not -O):

    python verify.py > verify-result.json
    python crosscheck.py > crosscheck-result.json

The first program certifies all prime inventory inputs, checks unique case coverage over the 24 combinations of 3 and 5 statuses for each target parity, and computes every bound with fractions. The second independently enumerates full joint periods for each listed prime, and scans all relevant candidate tail periods rather than finding the least candidate per gcd. The two programs produced identical 23 leaf bounds and tail probabilities. The receipt binds the exact inputs and local outputs.

Discovery used a sparse linear program on the full period-180 inventory, with a nonnegative auxiliary threshold z and excess variables for unknown primes, minimizing the sum of forced hit probabilities plus (k-|D|)z and all positive excesses. There were k-|D| copies of the tail excess. The integer weights were rounded and then verified exactly. At m=2520 the unconditioned objectives for k=19 odd and k=28 even were 3.0845019675664838 and 3.01864877776309; those did not certify the new bounds. Conditioning on 3 and sometimes 5 is the successful change. Larger unconditioned sweeps and several even-target LP attempts timed out, not an exact arithmetic failure. This is not an optimality assertion. No independent analytical review of this deduction or Lean verification has been performed.

Next: try increasing thresholds by further conditioning or by using correlations, and separately pursue an exact full-target disproof/proof. The 6286-bit concrete ECPP target already passed the eight middle shards and registered positivity job; do not rerun that completed calculation.
