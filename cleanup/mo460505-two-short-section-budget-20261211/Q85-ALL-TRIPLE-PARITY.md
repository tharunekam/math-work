# q=85 all-triple endpoint: parity obstruction and two remaining profiles

Conditional on W102's regular elementary-abelian ternary translation model, common-host weight-21 reduction. Original model, constructive ownership, and credit remain with W102 and earlier contributors. Extends PROJECTION-RESIDUE-OBSTRUCTION.md, MASS-TWELVE-DEFECTS.md and EQUAL-PROJECTION-OBSTRUCTION.md. This is not a proof of the registered root.

**Theorem (necessary relaxation).** At q=85, if D=45, all 15 distinct projected ordinary planes have multiplicity three and meet pairwise in exactly a point. Only the following two defect profiles remain (up to exchanging labels):

| U | F_s,F_t | x_s,y_s,x_t,y_t | residual allocation |
|---|---|---|---|
| 3 | 9,9 | 2,3,2,3 | e=2 at a neither-labelled chart |
| 5 | 3,9 | 0,1,2,3 | e=2 at the unique s-pure chart with g_s=1 |

In particular **split residual weight excludes D=45** at q=85, so D<=39 in the split case by the preceding projection residue theorem (or D<=35 when a size-four class occurs). No existence is asserted for either surviving profile.

## Exact defect relaxation

Use E=2, U<=5, F_s+F_t=27-3U, F_i>=2 divisible by 3, and 2x_i+y_i=F_i-2, where x counts pure deficits 2 and y counts pure deficits 1. A class of size four already forces D<=35. Without one, D=45 forces all triples; therefore L is a multiple of nine and 180+L is the exact moment expression from EQUAL-PROJECTION-OBSTRUCTION.md.

Enumerate the integer choices of U,F_s,F_t,x_s,x_t with F_s<=F_t by label symmetry. Represent every deficient pure chart with its exact pair (g_s,g_t) and baseline b=g_s+g_t; use two anonymous mixed charts (b=2), min(U,2) anonymous neither charts (b=3), and two anonymous zero-deficit charts (b=0). At most two charts can carry positive e, so every actual allocation is included, up to permutation of anonymous charts. Allowing extra zero-deficit charts and omitting additional prior constraints makes this a safe necessary relaxation. Enumerate two residual units on these categories with repetition. Test the actual positive multiplicity lists of f_i=e+g_i using the preceding small-mass and mass-nine classifications and the necessary mass-twelve reduced pattern constraint: after removing triples, reduced mass must be 0,9,12, with the mass-nine nontripled lists or at most four doubles at mass twelve. Leave larger masses unrestricted.

The exact integer moment test M=126+9U+3(x_s+x_t)+(3/2)sum(e^2+2be-3e) requires M>=180 and M-180 divisible by nine. The exhaustive relaxation returns exactly three rows, all with M=180:

| U | F_s,F_t | x_s,y_s,x_t,y_t | e allocation | odd incidence support |
|---|---|---|---|---|
| 3 | 9,9 | 2,3,2,3 | 2 at neither | 9 |
| 3 | 9,9 | 3,1,3,1 | 1 at mixed, 1 at neither | 5 |
| 5 | 3,9 | 0,1,2,3 | 2 at s-pure g_s=1 | 9 |

Here h=b+e is the number of distinct projected classes through a chart; the last column counts points with odd h. The companion q85-all-triples-audit.mjs at 65a7db202f09686132eaf85934803f90d10cb8fe encodes the complete finite test, including the parity-line enumeration below. Independent local Python combinations-with-replacement loops returned the same three rows. This is a necessary relaxation, not a search for geometric realizations.

## Parity lemma (independent of the finite defect enumeration)

Suppose 15 distinct planes in PG(4,3) meet pairwise in a single projective point. Define h(C) as their incidence count and O as its odd-support point set. Then |O| cannot be five.

For each plane P its annihilator in the dual projective space is a line with four points, representing hyperplanes containing P. These 15 dual lines are pairwise disjoint: two planes contained in the same hyperplane would intersect in at least a projective line. Let S be their union, with |S|=60.

For any hyperplane H, a plane contributes either 13 or 4 incidences in H, with parity odd exactly when contained. Consequently |O intersect H| mod 2 is 1 exactly when H is represented in S. Assume |O|=5. Choose representative columns for O and let r be their rank. A linear functional gives five ternary evaluations, and its hyperplane belongs to S exactly when the evaluation word has even Hamming weight (the number of zero evaluations is odd). Including the zero functional, there are 2*60+1=121 such functionals. The evaluation map has kernel size 3^(5-r). Its inverse image of the even-weight words has size divisible by 3^(5-r); as 121 is not divisible by three, r=5. Thus O is a projective basis and the dual set S is exactly the projective words of even positive weight in F3^5. These comprise 20 weight-two points and 40 weight-four points.

Consider any projective line contained in S. Its two-dimensional vector space has n active coordinates (nonzero on at least one word). For each of its four projective points j, let c_j count active coordinates vanishing there. Each active coordinate is a nonzero functional on the two-space and vanishes at exactly one projective point. Therefore sum_j c_j=n, and all n-c_j are positive even weights. Every c_j has the parity of n, and summing four such numbers forces n even. Since n<=5, n<=4. Rank two requires at least two distinct kernels among active coordinates; each nonzero c_j is even, so n=4 and the kernel counts are 2,2,0,0 in some order. Hence every line contained in S has two weight-two and two weight-four points. Fifteen disjoint such lines would use 30 weight-two points, but S has only 20. Contradiction.

The split-residual row above has |O|=5: two unmodified neither-labelled points, one modified mixed point and two pure deficit-one points are odd; the modified neither point has h=4. The parity lemma excludes it. This leaves the two concentrated rows in the theorem. Independently enumerating the 121 projective words and their even-weight lines in Python returned 20 weight-two points, 40 weight-four points, and exactly 60 lines in S, each with weight pattern (2,2,4,4). The parity proof does not rely on that enumeration.

## Native receipt: preceding ProjectionResidueObstruction

Run 48992959816, job 150691495384, completed successfully on c2b8227ae8c01a6bd5d4443fbbb2d93dbf6a4c82. Exact Lean source blob faf44e0b52bef698f1f45f84f2de7d9b9d77922b; compiler SHA-256 f06799de897bedff571b97be21ecbcced2c25ff72eb642218abc9fbb596be5ea. Actual compiler reports: small_cover_impossible, fibre_triples, affine_pair_contradiction, endpoint_bound use [propext, Quot.sound]; five_class_signs, six_class_signs, slice_parity use [propext, Classical.choice, Quot.sound]. Artifact 16625095550, 5361 bytes, digest sha256:166acd46eca6660ed2154621ec65d1333bef5836f6c8684b18a59b8b711e9b5f. Logs and metadata checked; ZIP not independently extracted. This confirms the repaired arithmetic module, not the preceding geometry or the root.

Independent owner review of the new geometry and finite relaxation is required. The two remaining concentrated profiles are not yet excluded, and the new proof is written mathematics, not a new Lean acceptance. No submission or self-review.
