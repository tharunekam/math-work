# Averaging the omitted reflected pair in odd dimension

In centrosymmetric-block-permanent.md let n=2m+1, fix any odd block score χ, and let A²=Σ_{i=1}^m (Sχ)_i² with every reflected pair included. Then for every existing supporting line j,

    per(S)/(n!/n^n) ≥ F_j−jD_j + D_j A²/(1+D_j) − D_j/4.

The earlier bound with the worst pair removed remains available. The new bound can use a single test over all pairs. The constant 1/4 in the underlying averaged squared-bias deficit is sharp.

Fix a symmetric positive tilt and choose its middle-column multiplier to set the sum of the row probabilities of selecting that column to one. Let u_i denote that probability in either row of reflected pair i and b_i=(Pχ)_i. Write r_i=u_i/(1−u_i) and Z=Σ over all rows of u/(1−u). Conditional on exactly one row selecting the middle column, the omitted pair is i with probability 2r_i/Z. If the middle row is selected, all pairs survive. For each surviving pair, the row law conditioned on avoiding the middle column has bias b_i/(1−u_i). The expected sum of surviving squared biases is therefore

    Σ_i b_i²(1−2r_i/Z)/(1−u_i)².

The bound |b_i|≤1−u_i follows from the zero central score. Write I for the subset where the coefficient in front of b_i² is less than one. Its total loss relative to Σ_i b_i² is bounded by Σ_{i∈I}(2r_i/Z−2u_i+u_i²). For s=Σ_I u_i, R=Σ_I r_i, and t=Σ_I u_i² we have 0≤s≤1/2, R≤s/(1−s), Z≥2R+1−2s and t≤s². The latter two inequalities count all remaining rows; the central row may have zero or positive mass. Hence the loss is at most

    2s/(1−s+2s²)−2s+s² ≤ 1/4.

For the last inequality multiply the difference by 4(1−s+2s²). The numerator becomes (1−2s)²(1+3s−2s²), which is nonnegative. Equality of the scalar loss occurs when one reflected pair has u_i=1/2 and |b_i|=1/2, with other middle-column probabilities zero. It can also be approached from positive row laws.

Average the conditional supporting-line bound before applying the tilt penalty. Writing B²=Σ b_i² and K=Σ KL(S_i||P_i), Pinsker and the triangle inequality give K≥(A−B)². The conditional normalized balanced-count probability before the tilt is at least one under the earlier baseline inequality, so multiplying by exp(K) adds at least K. Completing the square in (A−B)²+D_j B² and restoring the middle-column and block-capacity factors proves the formula above.

For a known uniform bound U on the u_i, one may replace 1/4 by min(1/4,U(3−U)²/(16(1−U))). Indeed R≤s/(1−U), t≤Us gives a loss bounded by Us[1+2(1−2s)/(1−U(1−2s))]. Replace the last denominator by 1−U and maximize the resulting quadratic in s. In the branch where K is bounded, binary data processing gives 2 KL(Bernoulli(S_ic)||Bernoulli(u_i))≤K. This allows a computable U from upper bounds on the true middle-column entries.

The verifier enumerates 1,770 rational middle-column mass allocations with three reflected pairs. It checks the maximum loss including every possible positive-deficit subset by taking positive parts and attains exactly 1/4. OrphanDeficit.lean states the scalar inequality used above. The full registered A085807 comparison remains open for orders 22–69.
