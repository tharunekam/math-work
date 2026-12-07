# A three-mark side has mass greater than thirteen fourths

In any finite positive support-minimal stationary counterexample to the normalized coefficient-eight square-cover inequality, a part with exactly three marks on the generic sequence must have mass greater than 13/4. Denote its mass by A and that of the opposite part by B. The preceding mass theorem THREE_MARK_INCOMING_MASS.md gives A>3, and THREE_MARKED_21_10.md gives B≤21/10.

The opposing support has at most seven vertices by its distinct nonempty three-bit signatures. Consequently r=min(n_A−1,n_B−1)≤6. All residual in the A part is carried by its three marks. THREE_MARKS_ANY_HALF.md bounds their combined mass by two, since all atoms weigh at most one and at most one exceeds one half. Therefore D_A≥Z_A²/2.

Put P=AB, v_i=V_i/P and C=Pd(1−d), where d is the fraction of total edge incidence oriented from A to B. DISTANCE_INTERACTION.md shows that the lower cost orthogonal to all additive regressions is at least 4[w v_A²+(1−w)v_B²+τ²/6] with v_A+v_B+τ=C. Fix y=1/4. Complete the square first in the two v variables and apply weighted Cauchy to (v_A−y)+(v_B−y)+τ. This gives

    w v_A²+(1−w)v_B²+τ²/6
      ≥ 2y[w v_A+(1−w)v_B]−y²
           + (C−2y)²/[6+1/w+1/(1−w)].

There is no sign condition on the two shifted variables. Thus each old 2V_i coefficient becomes (2−2/P)V_i+1/4 in the upper estimate. After pooling, the additional quantity 4(C−1/2)²/[6+1/w+1/(1−w)] is subtracted. This is compatible with the residual regression and its stationary completion charges exactly as in UNRESTRICTED_FIVE_HALVES.md.

The complete domain is 3≤A≤13/4, 6/5≤B≤21/10. The latter lower endpoint is conservative because (A−1)(B−1)>1/2 gives B>11/9. The upper estimate uses the full admissible ranges for Z, the share Z_A/Z and the excess share T_A/T. The ordered incidence identity gives C=(A+T_A−Z_A)(B+T_B−Z_B)/(AB), so interval products of the nonnegative source masses give rational lower and upper bounds on C. The extra square uses zero when its C interval contains one half. The coefficient endpoints 2−2/(ab), 2−2/(AB) are strictly positive throughout. All other costs and candidate price choices are those of UNRESTRICTED_FIVE_HALVES.md. This argument does not use the count of marks in B beyond its seven-vertex support bound.

Run `node verify_three_mark_thirteen_fourths.mjs` beside three_mark_thirteen_fourths_trees.json and compare stdout with three_mark_thirteen_fourths_receipt.json. Every nonempty leaf must have a strictly negative signed rational upper bound. The eight rational replays contain 3,905,536 nodes and 1,952,772 leaves, of which 17,573 are empty. The greatest depth is 31. The conclusion is a necessary stationary mass bound and does not settle the registered theorem.
