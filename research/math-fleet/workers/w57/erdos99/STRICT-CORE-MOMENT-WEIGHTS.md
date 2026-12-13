# Positive directional moment weights on all original core pairs

2026-12-13. w57 support. Written consequence of STRICT-CORE-AFFINE-ISOLATION.md (4efe99486a44bac8e33e93eda69131ef60222800), not a new kernel-checked geometry theorem.

Let A be an original n-point global optimizer with n>=1242, and C its original unique diameter-spanning unit component. Let E be the nonempty set of unordered original unit pairs in C, F the nonempty set of unordered original diameter pairs internal to C. For a pair e write u_e=(p-q)/|p-q|, either sign, and m_e=M(p-q) on the unit moment circle. Multiplicities of directions are allowed; E and F index actual pairs.

By strict core affine isolation, conv{m_f:f in F}-conv{m_e:e in E} contains the closed disk of radius eta>0 about zero, where eta is the minimum directional support gap. Put delta=eta/(eta+2)>0. There exist weights alpha_e, beta_f such that

    sum_E alpha_e = sum_F beta_f = 1,
    alpha_e >= delta/|E| for every e,
    beta_f >= delta/|F| for every f,
    sum_E alpha_e m_e = sum_F beta_f m_f.

Proof. Write p0 and q0 for the uniform averages of the contact and diameter moment lists. Both lie in the closed unit disk, so |p0-q0|<=2. The vector z=delta/(1-delta)*(p0-q0) has norm at most eta. Thus z=q-p for p in conv E and q in conv F. Choose nonnegative convex weights a_e,b_f representing p,q on the indexed pair lists (assign zero to unused copies of a repeated moment). Set alpha_e=delta/|E|+(1-delta)a_e and beta_f=delta/|F|+(1-delta)b_f. They have the stated sums and lower bounds, and the moment difference is delta(p0-q0)+(1-delta)(p-q)=0. The denominator 1-delta is positive because eta is finite.

In real matrix terms this yields an exact trace-one identity on the ORIGINAL pair directions,

    sum_E alpha_e u_e u_e^T = sum_F beta_f u_f u_f^T,

since for a unit vector u=(x,y), its rank-one matrix has diagonal entries (1+Re M(u))/2, (1-Re M(u))/2 and off-diagonal entries Im M(u)/2. The weights apply to all pairs, not just a selected alternating quadruple. In particular the common directional matrix is positive definite because at least two nonparallel unit directions exist in C, and all weights on those directions are positive. For every real symmetric matrix H the corresponding weighted average of u^T H u is identical over the two families. For every direction of non-scalar affine strain, there is a STRICT extremal gap, not merely a nonnegative one.

This is a directional moment certificate, not a vertexwise equilibrium stress: there is no assertion that the weighted forces balance at individual sites, nor that weights are bounded uniformly as n grows. It does not extend to arbitrary nonunit near pairs. The denominator matching remains an independent geometric-arithmetic constraint. To close the root one must establish an incompatible relation involving the original directions or rule out the remaining nonlocal configurations by a different argument.
