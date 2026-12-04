# Fractional multipliers for the shared moment method

For real weights and a fixed multiplier vector c in [0,1]^16, put m = sum c_i w_i. If m ≥ 1/2, the vector s_i = c_i w_i/(2m) is a feasible half. Thus a counterexample must satisfy 25 Q(c*w) > 4m^2. The weaker 25 Q(c*w)>1 follows as well. For rank-one M=ww^T the left side and the squared term are linear forms in M, so either form can be added as a guarded linear inequality without assuming sufficiency of the relaxation.

The attached JS check certifies one failure of the weaker cutoff by the displayed pseudo-moment: mask 53895 with a fixed extra coefficient 3/5 at vertex 6 has mass 3113/6200 > 1/2 and relaxed energy 60990/1550000 < 1/25. This excludes that one matrix, not necessarily all possible matrices for the same mean. The separate centered-PSD certificate does exclude all of them at this mean under its own stronger constraints.
