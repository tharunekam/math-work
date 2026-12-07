# Excluding three marked vertices opposite four

There is no finite positive stationary counterexample in the support-minimal reduction with exactly three marks on one side and four on the other. Assume for contradiction a finite positive support-minimal stationary counterexample to the normalized coefficient-eight square-cover inequality. One side has exactly three marks and the other exactly four marks along the eventually fixed generic sequence. Write A for the total mass on the three-mark side and B for the total on the four-mark side.

THREE_MARK_INCOMING_MASS.md gives A>3 and THREE_MARKED_21_10.md gives B≤21/10. FOUR_MARK_SINGLETONS.md gives a marked A vertex of weight h>4/5, whose predecessor signature on the four B marks is a singleton. The other three singleton signatures are occupied, all other A weights are at most 1/2, and the heavy vertex's own residual satisfies r_h²≤3(h−1/2)(1−h)/4. These are premises proved separately for the stationary problem.

Let S be the total weight on the four singleton signatures. The four marked B vertices spend at least 2A−S total outgoing mass. Since all unmarked B residuals vanish and weights are at most one, Z_B≤4−2A+S. In particular

    s₀=2A−4+Z_B ≤ S ≤ h+3/2 ≤ 5/2,
    h ≥ max(4/5,s₀−3/2),  A≤13/4−Z_B/2.

The stationary part product yields B>1+1/[2(A−1)]≥11/9, so the replay may include the slightly larger B interval starting at 6/5.

## Two collision corrections and a residual moment

There are at most 15 A vertices by distinct nonempty four-bit signatures. At most eleven are outside the four singletons. For any certified lower bounds S≥s≥2 and h≥x≥4/5, the squared weights on A satisfy

    Σ_A p² ≥ x²+(s−x)²/3+(A−5/2)²/11.

Apply Cauchy to the three lighter singletons and to the at most eleven remaining weights. The function h²+(s−h)²/3 is increasing in h for 4h≥s, which holds since s≤5/2. We may first lower S to s since S≥s≥2≥h. Also A−S≥A−5/2>0.

Let q bound r_h from above. The function (h−1/2)(1−h) decreases on [4/5,1], so take q to be an outward square-root upper bound using the established lower bound on h. The total unweighted residual R on the three A marks satisfies

    R ≥ max(Z_A,2Z_A−q).

Indeed Z_A≤R/2+(h−1/2)r_h and h≤1. THREE_MARK_DIAGONAL.md gives a squared collision fraction on B of at least 1/7+(7/24)[12/7−(3−R)/B]_+². This improves the earlier replacement R≥Z_A. Finally the total mass on the three A marks is at most h+1≤2. Their two lighter weights sum to at most one. Consequently

    D_A≥Z_A²/2,  D_A≥(Z_A−q)_+².

The first bound is the ordinary moment inequality on marks, and the second uses only the two lighter marks, whose combined first moment is at least Z_A−h r_h≥Z_A−q.

## Finite stationary parameter reduction

Use both fourth-moment rows, the two path completion bounds, the excess charges and the rational subdivision proof specified in THREE_MARK_INCOMING_MASS.md. In addition to the corrections above keep the earlier three-mark collision lower bound on A with support size 15. On a rational box [a,A]×[b,B] write z_a,z_b for the lower endpoints of the two first moments and Z_a for the upper endpoint of the first. The verifier sets s=2a−4+z_b and x=max(4/5,s−3/2). If z_b>13/2−2a or x>1 the box is empty. Otherwise a binary integer square-root finds the smallest nonnegative multiple of 1/4096 whose square is at least 3(x−1/2)(1−x)/4. Use R≥max(z_a,2z_a−q) and d_A=D_A/Z_A≥max(z_a/2,(z_a−q)_+²/Z_a), interpreting the last term as zero at Z_a=0. All remaining tests are those of THREE_MARK_INCOMING_MASS.md.

The slab forest covers all A∈[3,13/4], B∈[6/5,21/10] with full admissible intervals for the first residual amount, its relative part share and the relative excess share. The exact proof requires a strict rational contradiction on every nonempty leaf. The floating discovery and candidate-price choice are aids only. No confidence is assigned to estimates or sampled extrema.

Run `node verify_three_four_mark.mjs` beside three_four_mark_search_trees.json and compare the complete output with three_four_mark_receipt.json. The full exact replay visits 1,299,082 nodes and verifies 649,543 leaves, 26,426 of them empty, with maximum depth 33. In the high-mass discovery slabs a conservative tolerance retains equality boxes for further subdivision. These conclusions are conditional on the stationary square-cover reduction and its earlier mass and marked-support lemmas. They do not close the registered extremal conjecture.
