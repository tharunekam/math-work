# Robust low-rank approximation consequence of the degree commutator

This addendum uses the verified rank/perturbation lemmas and the mathematical centered fourth-moment estimates in degree_commutator_rank.md. The full Frobenius/spectral argument here is mathematical, not an additional Lean declaration.

For a finite actual C4-free graph with adjacency A, D=diag(g-1), leave L=J+D-A^2, put u=1/sqrt(N), A0=A-d uu^T, B0=[A0,D], B1=[d uu^T,D]. For any real gamma != 1 and lambda, let M=L-gamma D-lambda I. Take any real N-by-N matrix X of rank at most k, not necessarily symmetric. Put F2=tr(B0 B0^T) and F4=tr((B0 B0^T)^2).

The exact robust rank inequality is
  4 ||A0||_op^2 ||M-X||_F^2 >= (1-gamma)^2 [ F2 - sqrt((2k+6) F4) ]_+.

Proof: [A,M-J]=(1-gamma)[A,D]. Consequently
  [A0,M-X]=(1-gamma) B0 + Z,
  Z=(1-gamma)B1+[A,J]-[d uu^T,M]-[A0,X].
The first three summands of Z have rank at most 2 each, and the last at most 2k. Let P project onto the column space of Z. Then (I-P)Z=0. Orthogonal projection and Frobenius Cauchy give
  ||[A0,M-X]||_F^2 >= (1-gamma)^2 ||(I-P) B0||_F^2
  = (1-gamma)^2 (F2-tr(P B0 B0^T))
  >= (1-gamma)^2 (F2-sqrt((2k+6)F4)).
The LHS is nonnegative and <=4||A0||_op^2||M-X||_F^2. This avoids any bound on the magnitude of X.

At every fixed offset, with beta=2j+3/2, degree surplus variance V>0 and central fourth moment mu4, the preceding centered argument gives F2/(Nd)->2V and F4/(Nd^2)->2(mu4+2V^2). Also ||A0||_op^2<= (1+beta)d+O_j(1). Indeed on u-perp the degree/leave row bound gives ||A x||^2 <= ((1+beta)d+O_j(1)) ||x||^2, and A0u has norm O_j(1); decompose an arbitrary unit vector along u and u-perp and apply two-term Cauchy. Thus if k/N has limsup <=rho, for fixed gamma!=1 (even varying lambda),
  liminf ||M-X||_F^2/N >= (1-gamma)^2/(4(1+beta)) *
      [2V - 2 sqrt(rho (mu4+2V^2))]_+.
The coefficient is positive for rho<V^2/(mu4+2V^2), matching the rank threshold but supplying a stable distance rather than merely excluding exact representation.

At nearest-band p->1/2, beta=3/2, V=1/4, mu4=1/16. In particular for gamma=lambda=0, every rank-o(N) real approximation X satisfies
  liminf ||L-X||_F^2/N >= 1/20,
even if tau=0. This is weaker than the N/6 impurity bound for exact indicator partitions, but covers arbitrary real, potentially non-block-constant approximations. It is not an Nd-scale bound and does not exclude all witnesses.

Finite exact positive control (outside the Ramsey scale): disjoint union of ten P3 graphs, N=30,d=1, gamma=lambda=0, X=J, k=1. Rational matrix evaluation gives F2=340/9, F4=5960/81, max absolute row sum of A0^2 =62/15, ||L-J||_F^2=50. The bracket is 340/9-8 sqrt(745)/9 >0 and the finite inequality holds even with the exact row-sum upper bound substituted for ||A0||_op^2. No claim of comprehensive novelty or solution to the root.
