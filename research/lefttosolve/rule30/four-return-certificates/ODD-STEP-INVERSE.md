# Sharp inverse theorem for odd-step three-term progressions

Let E be a Haar-measurable subset of the 2-adic integers. Select a uniform middle Y and an independent uniform odd step D. Suppose the probability of Y−D, Y, Y+D all belonging to E is zero.

**If the density of E exceeds 3/8, it is contained up to null sets in a unique union of four classes modulo eight that itself has zero odd-step triples. There are exactly fourteen possible unions. The threshold 3/8 is sharp.** The same result holds literally for finite dyadic cyclic groups of order at least eight. For the finite statement pull the set back to the 2-adic integers; both the set and its model are then unions of entire finite cylinders. By translation and scaling it applies within any dyadic cylinder when the steps are restricted to precisely its depth.

For the finite Rule 30 phase tests, a three-section obstruction valid at every odd multiplier therefore has a concrete consequence. If the admissible phases occupy a positive fraction in five of the next eight subcylinders, their total fraction inside the parent cylinder is at most 3/8. If the fraction exceeds 3/8, the containing pattern is unique. This controls phase sets under the stated odd-step hypothesis. The singleton frequency theorem remains open.

## Reduction to two sumsets

Rescale the even part of E to A and the odd part to B, with respective Haar measures a and b. For any set U, write U_0 and U_1 for its two parity pieces after rescaling each back to the whole group. Then μ(U_0)+μ(U_1)=2μ(U). In this normalization the two forbidden configurations say that A_0+A_1 misses B, and B_0+B_1+1 misses A. For example a pair of even endpoints has rescaled coordinates 2s and 2t+1; its odd middle has rescaled coordinate s+t. For odd endpoints the extra unit in the second sum follows from taking the middle of 2b+1 and 2d+1.

For Haar-measurable inputs use the representatives consisting of their density-one points on dyadic cosets. If x and y are density-one points, choose a common dyadic scale at which their respective input cosets are each more than three quarters occupied. Throughout the coset of x+y at that scale, the reflected sets have intersection of positive measure. A density-one point of the forbidden output cannot lie there, since that would give positive triple probability. This establishes the sumset exclusions for the chosen representatives and preserves all measures.

We may suppose both parity halves have positive measure; otherwise the enclosing parity class gives a half-density model. The exclusion with an opposite-parity middle implies a≤1/2 and b≤1/2, since two reflected sets of relative measure more than one half overlap. Translation of E by one interchanges the parity halves and preserves the hypothesis, so take a≥b. The density assumption gives a+b>3/4, hence a>3/8 and b>1/4.

## The denser half

First suppose both A_0 and A_1 have positive measure. The inner measure of their sumset is at most 1−b, strictly smaller than 2a. Kneser's sumset theorem gives a compact open stabilizer H and the equality μ(A_0+A_1)=μ(A_0+H)+μ(A_1+H)−μ(H). In particular μ(H)≥2a+b−1>1/8. The proper open subgroups of the 2-adic integers have dyadic index, so μ(H)≥1/4. [Kneser's theorem as stated in Griesmer, Proposition 1.1](https://www.ams.org/tran/2014-366-04/S0002-9947-2013-06022-9/S0002-9947-2013-06022-9.pdf)

If μ(H)=1/4, the sum is a union of quarter classes. It has measure less than 3/4 and therefore at most 1/2. Kneser's equality would give 2a≤1/2+1/4, contradicting a>3/8. The sum cannot be the whole group since it misses B. Its stabilizer consequently has measure one half. The sum is one parity class. Each summand lies in a single parity class and B lies in the opposite class to the sum. Enlarge A_0,A_1 separately to their two indicated parity classes, and B to the opposite sum parity. The first exclusion still holds, and B now has just one parity, so the second exclusion holds as well. This is a half-density model with period eight in the original variable.

## When the denser half occupies one parity

It remains to treat A contained in one parity s, including the case in which one of its two pieces was empty. Inside that parity there is room h=1/2−a outside A, measured in the ambient rescaled group. Split B_0 and B_1 once more by parity, keeping the raw Haar measures of those four resulting pieces. Their measures sum to 2b.

The two combinations of subparities with i+j+1=s modulo two form a matching between the two pieces of B_0 and the two pieces of B_1. If both pieces of one such pair have positive measure, then each has measure at most h. Indeed, translate either by a point of the other and add one; the result lies in parity s and avoids A. The other pair contributes at most max(1/2,2h)=1/2, since a single piece has measure at most 1/2. We would then have 2b≤2h+1/2, contradicting a+b>3/4. Thus each of the two pairs has an empty side up to null sets.

Enlarge A to parity s. Keep one side of each pair that contains its occupied part, extending that side to its whole subparity. The enlarged B has measure one half. Its two pieces still have no sum of the forbidden parity, and the enlarged A has only one parity. This constructs the half-density model in the remaining case.

## Fourteen models and a sharp example

Exhaust all 256 subsets of the group modulo eight. The fourteen four-element subsets with no odd-step triple have the following decimal bitmasks, with class zero in the low bit:

`27, 51, 54, 85, 99, 102, 108, 141, 153, 170, 177, 198, 204, 216`.

Different such models intersect in at most three eighths, proving uniqueness above the threshold. At period sixteen the set {0,1,3,5,7,8} has density 3/8 and uses five classes modulo eight. Two even endpoints cannot have an odd middle with odd step, since its even sites differ by eight. Its odd sites lie in {1,3,5,7}, and no two of them sum to zero modulo sixteen, as required for middle 0 or 8. Thus no model contains this zero-triple example.

Run `node odd-step-inverse.js` to check all the masks at periods eight and sixteen. At period sixteen there are 3,387 zero-triple masks, including 126 above the threshold, each in a unique model. Exactly 96 masks outside all models attain the maximum size six. The theorem for arbitrary periods and measurable 2-adic phase sets is proved above.
