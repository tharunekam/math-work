# Four Gaussian contractions of the quadratic quartic obstruction

Let \(E=\mathbb R^3\) with its usual inner product. Let \(Q_{ab,ijk}\) be real, symmetric separately in \(a,b\) and in \(i,j,k\). These tensors form a 60-dimensional real vector space. They describe homogeneous quadratic fields of symmetric cubic tensors by
\[
 C(x)_{ijk}=\sum_{a,b}Q_{ab,ijk}x_ax_b,\qquad
 (J_x(w))_{ijk}=2\sum_{a,b}Q_{ab,ijk}x_aw_b .
\]
Write \(K(c,u,v)_i=\sum_{j,k}c_{ijk}u_jv_k\). Use the quartic obstruction from the Euclidean midpoint rigidity formulation credited to JD Jones. For this quadratic field it is
\[
 O_Q(x,v)=2K(C(x),v,K(J_x(v),v,v))
 +5K(J_x(K(C(x),v,v)),v,v)
 -4K(J_x(v),v,K(C(x),v,v)).
\]

Let \(x,v\) be independent standard Gaussian vectors in \(E\) and put \(t=\langle x,v\rangle\). Consider the four quadratic forms in \(Q\)
\[
 \begin{aligned}
 L_1(Q)&=\mathbb E\,\langle O_Q(x,v),x\rangle,\\
 L_2(Q)&=\mathbb E\,t^2\langle O_Q(x,v),x\rangle,\\
 L_3(Q)&=\mathbb E\,t\langle O_Q(x,v),v\rangle,\\
 L_4(Q)&=\mathbb E\,t^3\langle O_Q(x,v),v\rangle .
 \end{aligned}
\]
They all vanish when the polynomial \(O_Q\) vanishes identically.

**Proposition.** Every nonzero real linear combination of \(L_1,L_2,L_3,L_4\) takes both positive and negative values on the space of quadratic fields.

The five tensors specified by their nonzero components in the companion verifier have the following evaluations.

| Tensor | \(L_1\) | \(L_2\) | \(L_3\) | \(L_4\) | Positive coefficient |
|---|---:|---:|---:|---:|---:|
| 1 | 36 | 468 | 120 | 3384 | 178065 |
| 2 | −650 | −13230 | −2450 | −92610 | 30717 |
| 3 | 68 | 1084 | 196 | 6660 | 8010 |
| 4 | 54 | 1386 | 234 | 9882 | 216505 |
| 5 | 94 | 1018 | 118 | 3510 | 14040 |

Multiplying each row by its positive coefficient and summing gives the zero vector. The determinant of the first four rows is \(-258785280\). Every nonzero linear functional is therefore nonzero on at least one of these four rows. Its five evaluations have positive weighted sum zero, so at least one is positive and at least one is negative.

The table can be checked directly from the three summands of the obstruction. Sum over \(i,j,k,l,m,a,b,c,e\) from 0 through 2. Before the four Gaussian contractions, the contributions to the \(i\)-th component are
\[
 \begin{aligned}
 &4Q_{ab,ijk}Q_{ce,klm}\,x_ax_bx_c\,v_jv_ev_lv_m,\\
 &10Q_{ab,ijk}Q_{ce,blm}\,x_ax_cx_e\,v_jv_kv_lv_m,\\
 &-8Q_{ab,ijk}Q_{ce,klm}\,x_ax_cx_e\,v_bv_jv_lv_m .
 \end{aligned}
\]
The verifier reconstructs the symmetric tensor entries, contracts these monomials against the four weights, and computes each Gaussian moment twice, by pairings and by the product of coordinate double factorials. The arithmetic, weighted sums and determinant are exact integers.

This rules out a semidefinite certificate from a linear combination of these four rotationally invariant averages. The other polynomial coefficient equations remain available for the rigidity proof. The test tensors certify the signs of the averages.
