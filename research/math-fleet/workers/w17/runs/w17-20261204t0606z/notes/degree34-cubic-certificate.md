# Degree 17/50 certificate candidate

Status: exact integer coefficient certificate checked; Lean integration pending. Full target remains IN_PROGRESS with one sorry.

For nonnegative normalized weights on the exact Vega graph, assume every weighted degree is at most 17/50. Define p_j=(25/2)a_j(17/50-degree(j)). The archived linear dual identities give p>=0, sum p=1 and w_i=sum_j W_ij p_j/1050. The accompanying integer program checks all 4096 ordered triples of the symmetric cubic tensor.

The cubic equals 1050^3 times
  (2/25)(w10+w13)
  -(1-2degree(0))(w10*w11+w13*w8)
  -(1-2degree(5))(w10*w9+w13*w12).
Subtracting (p0-p5)^2 [1778112(p0+p5)+169344(p8+p9+p11+p12)] leaves a cubic with every symmetrized coefficient nonnegative.

For I0=N(core0), I5=N(core5), and fillers t2,t5, the capacity inequality mass(Ii)+w10+w13>=9-25D gives at least 1/2 at D=17/50. The filler mass is at least 9-26D=4/25>0. Thus the cubic controls the sum of the two proportional-fill energies by 2/25. A generic weighted two-slot greedy lemma should convert the better proportional half into the required mask and pivot.

This is a region extension, not a proof of the full target. Every finite coefficient is checked with exact safe integers. No floating-point numerical optimization is represented as a proof. Lean kernel checks and exact graph integration are pending.
