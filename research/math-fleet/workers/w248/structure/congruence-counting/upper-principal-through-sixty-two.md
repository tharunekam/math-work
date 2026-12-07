# Projective principal relations of length at most 62 above modulus 7001

For the original marked congruence graphs at every modulus n>7001, exactly 500 levels have a nonidentity integral projective principal relation of length at most 62. Six have shortest length 60 and 494 have shortest length 62. The largest level admitting either is **10232**. The only odd levels in the list are 7025, 7385 and 7395, each of shortest length 60. Every finite signed ball through radius 31 therefore has the full integral size for n≥10233. This cutoff is sharp, as the length-62 relation at 10232 identifies distinct endpoints in its radius-31 ball.

In the original signed terminal comparison, any mixed failure with T≤524 has projective principal systole at least 63. For n>7001 the same implication holds through T≤2469. In particular, for a putative mixed failure with T≤100, every connected two-step component of terminal centers lifts to an integral chart. These conclusions concern the given four generators at all indicated moduli.

## Complete congruence calculation

A projective path of length at most 62 has a midpoint decomposition X Y⁻¹ with integral projective heights at most 31 for both factors. If the product is principal modulo n, then after simultaneous choice of central signs the two primitive bottom rows agree modulo n. If these oriented rows agree integrally, their relative element is a pure integral shear. Its centered exponent must be an integral multiple of n to be principal. Its integral length is its absolute exponent, so in our interval the only such product is the identity. If the rows differ integrally, their coordinate differences have absolute value at most 2H₃₁, where the original integral normal-form traversal gives H₃₁=9403. Thus n≤18806.

For one fixed oriented row, two unimodular top rows differ by an integer shear offset. The half-ball traversal stores each occupied offset with its true projective height. Between unequal rows that agree modulo n, the difference of their base top rows is measured by the signed determinant of those tops, modulo n. Adding offsets u and v to the two top rows changes the resulting translation exponent by u−v. The relative product is principal precisely when this exponent vanishes. The native calculation first rejects determinant residues outside the possible offset difference and then compares every occupied offset at its true height. The minimum sum is the systole. Indexing the row difference by its unoriented primitive direction, and requiring positive cross product with the first row, counts each possible pair of oriented primitive rows up to simultaneous sign.

The half-ball contains 18,454,924 distinct integral projective matrices on 4,356,618 primitive-row fibers. The complete scan of all 11,805 levels from 7002 through 18806 encounters 129,734,884 congruent row pairs and 616,670 pairs of offset positions before the last offset and height tests. A separate odd-only scan of 5,902 levels encounters 51,778,250 congruent row pairs and 4,898 offset positions. Independent classifications from signed based words agree at all 1,181 odd calibration levels at cutoff 56 and all 946 odd calibration levels at cutoff 58, with 918 and 809 positive levels respectively. At every new positive level the verifier checks determinants, all four modular coordinates, a nonidentity integral difference and the exact integral marked heights of both endpoints.

A signed principal word in this range projects to a projective principal word unless its integral value is central. An integral value of −I has nonidentity finite reduction at these levels. In the other direction a nonidentity integral projective principal relation of length ≤62 must use a rotation, since a nontrivial principal pure shear has length at least n. Switching the central sign of that rotation produces the required principal signed lift at the same length. Consequently signed and projective first collisions have the same threshold here.

## Implications for the terminal sphere

A mixed failure with T≤524 is already excluded at n≤7001 by the finite signed-circle comparison. Even levels satisfy P≥3T/2. At each of the remaining three odd levels the complete signed translation circle through 60 and an explicit Euclidean word give the following exhaustive split candidates. Each entry states the greatest terminal size through which its signed lower bounds exclude P<T.

| Level | Remaining split exponent | Certified comparison limit |
|---:|---:|---:|
| 7025 | none | every terminal size |
| 7385 | 59 | 17696 |
| 7385 | 60 | 2742 |
| 7395 | 60 | 2469 |

The same two-sided signed circle count used in the finite comparison supplies these guarantees. Thus a small failure has shortest nontrivial principal length at least 63. A folded pure component in the two-step center chart contains a shortest nontrivial cycle of total right length L≥63. Its stars supply at least ceil(3L/2)≥95 right positions, each with both central signs. The two disjoint split cusps supply at least 12 further signed positions, giving at least 202. The sixty-step separation of opposite splits already rules out a common cusp component for T≤100. A folded cusp also has a distinct reflected cusp and the two folded stars exceed the same budget, even allowing the four possible missing signs per cusp. Since P<T and T≤100 would give P+T≤199, every component in such a failure lifts.

The data file `upper-all-principal-through-62.json` contains the complete 500-level classification and one exact pair of integral matrices per level. Run `node verify-upper-principal-through-62.mjs` to verify the witnesses, calibrations and three odd-level comparisons. Compile `short-projective-principal-fibers.cpp` in C++17 and give the verifier its absolute executable path to regenerate and compare all four complete censuses.
