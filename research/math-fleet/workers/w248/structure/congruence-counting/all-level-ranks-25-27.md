# Exact original signed spheres at radii 25, 26 and 27 for every n≥1341

For the stated generators S,S⁻¹,T,T⁻¹ of SL₂(ℤ/n), the ordinary signed sphere counts at the three radii equal the integral values (785672,1271244,2056916) except at the 791 moduli in signed-ranks-25-27-exceptions.csv. The CSV gives all three **actual** coefficients at each such modulus. In particular every n≥3099 has all three integral coefficients. These are absolute counts on the original group.

| Radius | Integral signed count | Moduli with an actual loss at that rank | Smallest signed count over n≥1341 |
|---:|---:|---:|---:|
| 25 | 785,672 | 43 | 785,424 |
| 26 | 1,271,244 | 403 | 1,269,364 |
| 27 | 2,056,916 | 791 | 2,046,876 |

Both later minima occur at n=1440. At n=2048 the radius-27 count is 2,056,262, agreeing independently with the Borel census of all 6,442,450,944 original matrices. All the actual adjacent comparisons between these three ranks are strict. A projective integral fiber through this radius can already contain four vertices, which occurs at n=1352,1366,1429,1440,1450,1549,1970.

## Enumerate one integral ball and resolve the possible divisors

Visit every integral projective word endpoint of distance ≤27 exactly once using the separating S-edges of the modular hexagon tree. At an oriented edge (g,gS) with nearer endpoint g at depth d, an outward face has x=gT^ε, y=xS, z=yT^ε and w=zS. Its child edges have nearer endpoints x,w at d+1,d+2. Their new face directions are ε,−ε, respectively. Start on both sides of the root edge. This gives 2,692,532 distinct matrices with exact integral word distances. Their 635,622 primitive bottom rows, up to sign, have maximum coordinate 2847. This tree recursion is independent of the matrix BFS and first-collision scan in principal-and-cusp-through-50.md.

Two integral matrices of radius at most 27 with equal bottom rows up to sign differ projectively by a pure translation T^a. If their reductions agree then n divides a. The word through the two endpoints has length at most 54 and an integral translation costs |a|, so n≥1341 forces a=0. It suffices to find the congruences between *different* integral primitive bottom rows.

Give a row either sign. A congruent pair differs by nv for a nonzero integral vector v. The primitive direction (i,j) of that difference has |i|,|j|≤floor(2·2847/1341). For each primitive direction, group all signed rows (c,d) by i d−j c. Sort each such line by its varying coordinate. Only separations of content at least 1341 can contribute. For a genuine difference of content h, test every divisor n of h with n≥1341. Compare all compatible top rows using the same overall sign. This procedure covers all n without an a priori finite list of exceptional moduli and never compares unrelated ray directions. In the inclusive radius-27 run it tests 176,506,966 signed row matches with multiplicity, or 1,138,158,270 top-row pairs. A surviving pair is grouped by its actual reduced projective matrix. Counting entire fibers handles overlaps of three or more integral representatives.

## Recover exact signed ranks from the fibers

At a cumulative cutoff r a nonempty projective fiber of multiplicity t loses t−1 vertices. Every integral nontranslation has both signed lifts at its projective distance by switching a rotation sign. A translation T^a with |a| equal to r or r−1 has only one signed lift in the integral r-ball; all earlier pure translations have both. The other signed lift costs |a|+2 by the reduced free-product spelling and parity. Since n>2r, two distinct integral pure translations of this ball cannot belong to a common reduced projective fiber. Thus a nonsingleton projective fiber of multiplicity t loses exactly 2(t−1) signed vertices, less one if it contains one of those boundary translations and a nontranslation. The checker applies the correction per fiber at each cutoff. No such boundary correction occurs in this particular computation.

Write L_r for the resulting cumulative signed loss and F_i for the Fibonacci numbers with F_0=0, F_1=1. At r≥4 the integral signed sphere has 4F_(r+2) vertices by the hexagon recurrence and the two delayed pure lifts. Hence the exact finite signed coefficient is 4F_(r+2)−L_r+L_(r−1). The previous radius-25 calculation independently reproduces all 43 exceptions and all 2,335 projective losses there.

## Independent original-matrix replay

A second checker starts at the identity modulo n and applies all four right marks to every newly discovered signed determinant-one matrix. It uses no projectivization, integral lifts, or fiber multiplicity correction. The following are the resulting coefficients and the actual signed cumulative ball at radius 27.

| n | g25 | g26 | g27 | Signed ball through 27 |
|---:|---:|---:|---:|---:|
| 1440 | 785,452 | 1,269,364 | 2,046,876 | 5,372,920 |
| 1839 | 785,672 | 1,270,888 | 2,055,252 | 5,383,040 |
| 2269 | 785,672 | 1,271,192 | 2,056,652 | 5,384,744 |
| 2048 | 785,672 | 1,271,244 | 2,056,262 | 5,384,406 |

Run `node verify-all-level-ranks-25-27.cjs --csv` to reproduce the exception table and check all four physical BFS prefixes. Run without the flag for the physical coefficient lists as well. The complete 2..1340 finite archive supplies the complementary small-level original counts.
