# Progression restrictions for actual line/ring agreements

Call a positive circumference \(n\) an agreement if the singleton Rule 30 center on the integer line at time \(n\) equals the center at that time on the singleton ring of circumference \(n\). For every positive \(n,d\),
\[
n,n+d,n+2d\text{ all agreements}\quad\Longrightarrow\quad 2^{35}\mid d .
\]
If all four positive circumferences \(n,n+d,n+e,n+d+e\) agree, then \(2^{32}\mid d\) or \(2^{32}\mid e\). These are unconditional consequences of the previously replayed finite phase screen and the exact first-wrap reduction. The rank-34 enumeration has two independent machine replays; its full numerical Lean replay remains unverified.

## Using the two phase lists

Odd positive circumferences always disagree. At \(n=2m\), agreement requires all the east-edge cells in the first-wrap test to be white. For \(m\ge41\), the first 40 tested cells already require \(m\) to lie in the 11 half-size residue classes of the rank-34 screen modulo \(2^{34}\). The rank-31 screen gives a further necessary condition on nine classes modulo \(2^{31}\). Two independent forward and reverse programs recovered every class at both ranks. Their original source, complete output, and SHA-256 hashes are recorded in the [rank-34 census](https://github.com/tharunekam/math-work/blob/0daecb55ad2b0a6466b1f5a43a12951996ac5d6b/research/math-fleet/workers/w383/temporal-dyadic/western-traces/eastern-population/uniform-row/first-wrap/diagonal-enumeration/paired-r34.json).

A separate direct physical evolution compares all positive circumferences through 82. Exactly circumference 8 agrees, and its half-size 4 lies in both lists. Thus both necessary conditions cover every positive circumference.

At rank 34, test the second and third entries for every possible start and every nonzero difference obtained from two of the 11 residues. There is no cyclic three-term progression, including the midpoint step that would repeat the first endpoint. A triple of actual agreements must therefore have \(d/2=0\bmod 2^{34}\). There are 100 distinct directed nonzero residue differences, 92 with a unique start, six with two starts, and two with three starts. For any fixed even positive separation that is not a multiple of \(2^{35}\), agreement pairs can consequently start in at most three circumference classes modulo \(2^{35}\).

At rank 31, all \(9\cdot8=72\) directed nonzero differences are distinct. If \(d/2\ne0\bmod2^{31}\), the pairs starting at \(n/2\) and \((n+e)/2\) must have the same starting residue. Hence \(2^{32}\mid e\), proving the four-corner assertion.

Run `node verify-agreement-progressions.js` to reproduce the difference counts and all 82 finite ring comparisons. Allowed phases remain necessary conditions. The density of unrestricted agreements and the signed balance of the ring diagonal are the two outstanding estimates in the proposed reduction.
