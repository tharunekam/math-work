# Progression restrictions for actual line/ring agreements

Call a positive circumference \(n\) an agreement if the singleton Rule 30 center on the integer line at time \(n\) equals the center at that time on the singleton ring of circumference \(n\). For every positive \(n,d\),
\[
n,n+d,n+2d\text{ all agreements}\quad\Longrightarrow\quad 2^{35}\mid d .
\]
If all four positive circumferences \(n,n+d,n+e,n+d+e\) agree, then \(2^{32}\mid d\) or \(2^{32}\mid e\). These are unconditional consequences of the previously replayed finite phase screen and the exact first-wrap reduction. The rank-34 enumeration has two independent machine replays; its full numerical Lean replay remains unverified.

## Using the two phase lists

Odd positive circumferences always disagree. At \(n=2m\), agreement requires all the east-edge cells in the first-wrap test to be white. For \(m\ge41\), the first 40 tested cells already require \(m\) to lie in the 11 half-size residue classes of the rank-34 screen modulo \(2^{34}\). The rank-31 screen gives a further necessary condition on nine classes modulo \(2^{31}\). Two independent forward and reverse programs recovered every class at both ranks. Their original source, complete output, and SHA-256 hashes are recorded in the [rank-34 census](https://github.com/tharunekam/math-work/blob/0daecb55ad2b0a6466b1f5a43a12951996ac5d6b/research/math-fleet/workers/w383/temporal-dyadic/western-traces/eastern-population/uniform-row/first-wrap/diagonal-enumeration/paired-r34.json).

A separate direct physical evolution compares all positive circumferences through 138. Exactly circumference 8 agrees, and its half-size 4 lies in both lists. Thus both necessary conditions cover every positive circumference.

At rank 34, test the second and third entries for every possible start and every nonzero difference obtained from two of the 11 residues. There is no cyclic three-term progression, including the midpoint step that would repeat the first endpoint. A triple of actual agreements must therefore have \(d/2=0\bmod 2^{34}\). There are 100 distinct directed nonzero residue differences, 92 with a unique start, six with two starts, and two with three starts. For any fixed even positive separation that is not a multiple of \(2^{35}\), agreement pairs can consequently start in at most three circumference classes modulo \(2^{35}\).

At rank 31, all \(9\cdot8=72\) directed nonzero differences are distinct. If \(d/2\ne0\bmod2^{31}\), the pairs starting at \(n/2\) and \((n+e)/2\) must have the same starting residue. Hence \(2^{32}\mid e\), proving the four-corner assertion.

Run `node verify-agreement-progressions.js` to reproduce the difference counts and all 138 finite ring comparisons. Allowed phases remain necessary conditions. The density of unrestricted agreements and the signed balance of the ring diagonal are the two outstanding estimates in the proposed reduction.

## Longer progressions and published dyadic records

A progression of **33 genuine positive agreement circumferences** can occur only at a step divisible by \(2^{59}\). This uses the earlier rank-34 numerical census plus nine published right-edge records through rank 57. Taking only the two later records printed in Rowland's original paper gives the bound \(2^{42}\) on the same spacing.

Specifically, the published odd record sites \((r,e_r)\) beyond the rank-34 screen are
\[
(39,91),(40,93),(42,103),(46,111),(49,119),(53,127),(55,133),(56,135),(57,137).
\]
The checked dyadic record law says that the value at site \(e_r\) complements after \(2^r\) ticks and repeats after \(2^{r+1}\). For \(e_r=2j+1\) and circumference \(2m\), the east-boundary test at time \(m+j\) requires site \(e_r\) of the moving right front to be white whenever \(j<m\). This covers all nine sites for \(m\ge69\). The direct startup check through circumference 138 leaves only \(m=4\); a separate direct computation at that half-size gives white at all nine sites at their respective times \(4+j\). Consequently, for every listed r two actual agreement half-sizes cannot differ by an odd multiple of \(2^r\). The numerical record values are prior data from Eric Rowland and the OEIS extension credited to Rowland, Miles Wilson, Andrea Frasca and Marc Cohn. [Published values and credits](https://oeis.org/A094604/internal) · [Rowland, *Local Nested Structure in Rule 30*](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)

For k equally spaced agreeing half-sizes with step h, write \(v=v_2(h)\). Their pair differences include \(2^j h\) for every \(0\le j\le\lfloor\log_2(k-1)\rfloor\). Hence the entire interval from v to \(v+\lfloor\log_2(k-1)\rfloor\) must miss the nine listed ranks. The first three terms already force \(v\ge34\). The remaining valuations below 58 are as follows.

| Number of equally spaced agreements | Possible v below 58 |
|---:|---|
| 3 | 34, 35, 36, 37, 43, 44, 47, 50, 51 |
| 5 | 34, 35, 36, 43, 50 |
| 9 | 34, 35 |
| 17 | 34 |
| 33 | none |

The actual circumference step is \(2h\), supplying the last power of two in the stated bound. At the 33-term level every valuation from 34 through 57 is excluded by a two-point test. The alternative source bound using only ranks 39 and 40 excludes valuations 34 through 40. The list gives necessary conditions only.
