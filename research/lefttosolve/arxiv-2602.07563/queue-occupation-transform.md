# The matching triangle as a positive-population queue at every feasible endpoint

The division-free recurrence in Wästlund’s Theorem 8 gives a finite positive holding-path representation of the physical transform, including an infinite horizon in the last square stage. The earlier death-queue derivation used a limit from \(m>k\) at that endpoint. The following formula uses only finite sums and divisions by nonzero pivots throughout the physical disk. It uses the already established [physical H1 bridge](PHYSICAL_H1_KERNEL.md).

In stage \(i\), write \(\nu=m-i\), \(h=n-k+i\), and \(\tau=z/h\). Let \(e_r\) be the transform entering the stage with \(r\) old survivors, where \(0\le r<i\). One new particle is born. For \(q=i,\ldots,1\), define the positive-population occupations by
\[
  (\nu+q-q\tau)\,U_q=e_{q-1}+(q+1)U_{q+1},
  \qquad U_{i+1}=0.
\]
On the disk \(|z|<mn/k\) the left factor is nonzero. Multiplication by \(h\) identifies it with the original interior pivot at \(j=i-q\). The outgoing endpoint vector is
\[
 E_0=U_1,\qquad E_q=\nu U_q\ \ (1\le q\le i).
\]
The zero-state formula counts the incoming rate-one flux of the last death. When \(\nu=0\), every path ultimately reaches this absorbing state and all other endpoint entries vanish. Begin the first stage with \(e_0=1\) and use the preceding stage's \(E\) as the next \(e\).

For \(d\ge1\), set \(B_d=\sum_{q=1}^i\binom qd U_q\), and write \(M_\ell=\sum_{r=0}^{i-1}\binom r\ell e_r\). Multiplying the descending recursion by \(\binom qd\) and summing yields
\[
 (\nu+d-d\tau)B_d=M_{d-1}+M_d+(d+1)\tau B_{d+1},
 \qquad \sum_{q=0}^i E_q=M_0+\tau B_1.
\]
Indeed \(q\binom qd=d\binom qd+(d+1)\binom q{d+1}\), while \((q+1)\binom qd=(d+1)\binom {q+1}{d+1}\). The shifted occupation terms telescope; at degree zero the sole surviving boundary term \(U_1\) is exactly the incoming absorption flux.

Let \(S(\nu,d)=(\nu+1)\cdots(\nu+d)\), with \(S(\nu,0)=1\). Define
\[
 F_i(0)=\sum_{q=0}^i E_q,\qquad F_i(d)=B_d/S(\nu,d-1)\quad(d\ge1).
\]
The earlier endpoint binomial moment is \(M_d=S(\nu,d)F_{i-1}(d)\): for \(d>0\), zero-state absorption contributes nothing and the preceding horizon is \(\nu+1\). This also holds for stage one from the deterministic initial vector. After canceling positive \(S\)'s the formula at \(d\ge1\) reads
\[
 (\nu+d-d\tau)F_i(d)=F_{i-1}(d-1)+(\nu+d)F_{i-1}(d)
                +(d+1)(\nu+d)\tau F_i(d+1).
\]
On setting \(L_{ij}=F_i(i-j)\) the terms are exactly the two predecessor entries and the current-row interior coupling in the original triangle. At \(j=0\) the off-triangle moments \(F_{i-1}(i)\) and \(F_i(i+1)\) vanish by binomial support. At \(j=i\) the second telescoping formula gives \(L_{ii}=L_{i-1,i-1}+(z/h)L_{i,i-1}\). Uniqueness of the triangle identifies the physical transform with the queue's terminal mass.

Finally at normalized \(u=kz/(mn)\), every discounted holding splits into its undisturbed exponential transition factor and \((1-\alpha u)^{-1}\), where
\[
 \alpha=\frac{mn q}{k(\nu+q)(n-k+i)}\in[0,1].
\]
Expanding the finite recursion from the deterministic empty population gives a positive mixture of these products with weights independent of \(u\). Setting \(z=0\) in the total-moment conservation identity proves the probabilities sum to one. A path has at most \(2k-1\) positive holdings, since each stage advances once, at most \(k\) particles die, and if all die at least the last horizon ends with zero population. Nonvanishing of a positive sum of such complex products on the full disk is the remaining H3 question.
