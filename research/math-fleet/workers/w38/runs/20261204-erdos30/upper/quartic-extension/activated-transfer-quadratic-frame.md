# Activated transfer counts give a full quadratic frame

Status: complete ordinary construction and variance bound, not Lean checked. This is a positive-operator lower bound for the genuine site-Schur complement. The comparison with the forbidden Sidon collision operator remains OPEN.

## 1. A third-moment-matched count law

Use the variable-total parameters K=2^20, t>=64 divisible by4, r=Kt, B=tr(r-1/2), m=B/2, p=r/B, and

s=sigma^2=r(1-p)/8,
v=nu=[B^2p(1-p)-s]/[4(B-1)].

Put rho=64/K. Choose a common event E of probability rho. Outside E set both block vectors Z,Y to zero.

Conditional on E, construct Z andY independently. Each vector is itself inactive with probability1/2. If active, choose uniformly an ordered pair of distinct blocks(j,l), and put +A at j,-A at l, and zero elsewhere.

For Z, A is an even integer with E A^2=t s/rho. Use the unique rational mixture of the two neighboring even amplitudes bracketing the square root. For Y, use neighboring integer amplitudes with E A^2=t v/rho.

Then

sum Z=sum Y=0,
E Z_j^2=s, E Y_j^2=v,
E Z_jZ_l=-s/(t-1), E Y_jY_l=-v/(t-1) for j!=l,
E Z_jY_l=0.

All central joint moments of total degree3 vanish, because conditional on E each vector is independently sign-symmetric. Thus every joint count moment through degree3 agrees with the small-amplitude variable-total law.

The chosen amplitudes satisfy

A_Z<=r/16+2, A_Y<=r/16+1.

Indeed their target second moments are at most r^2/512 and r^2/256. Hence

|Z_j|/2+|Y_j|+1 <=3r/32+3<=r/8

for r>=96, much smaller than our actual r. Selecting(r+Z_j)/2+/-Y_j sites of each parity therefore keeps counts, even after conditioning on one site, in the range required by the previous cubic proof. In particular genuine distinct fourth moments remain in[p^4/16,3p^4].

All distributions are finite and rational. Their first three site moments agree exactly with the previous law by the falling-factorial formula. The same cubic repair, local probabilities, exact color margins, and quartic-completion bounds apply.

## 2. Exact frame identity for transfer directions

For a symmetric t-by-t matrix H satisfying H1=0,

sum_(j<l)(H_jj+H_ll-2H_jl)^2
 =2||H||_F^2+t sum_j H_jj^2+(tr H)^2.

Expand the square. The diagonal-square terms give(t-2)sum H_jj^2+(tr H)^2. The cross term becomes+4sum H_jj^2 because the off-diagonal row sum is-H_jj. The off-diagonal square term is2||H||_F^2-2sum H_jj^2. Adding gives the result.

Unlike a vector whose entries all have equal absolute value, the transfer directions miss no nonzero quadratic form on1 perpendicular.

## 3. A single activated transfer vector

Consider, conditional on E, a vector X which is zero with probability1/2 and otherwise a uniform signed transfer with amplitude A. Write u=E A^2 and w=E A^4>=u^2.

Its covariance is[u/(t-1)]P, where P=I-J/t. For H1=0,

E(X^T H X)=u tr(H)/(t-1),

E[(X^T H X)^2]
 =w/[t(t-1)] * [2||H||_F^2+t sum H_jj^2+(tr H)^2].

Using t sum H_jj^2>=(tr H)^2 and w>=u^2, the trace-dependent contribution to the variance is nonnegative for t>=2. Therefore

Var(X^T H X | E)>=2u^2||H||_F^2/[t(t-1)].

The independent1/2 activation matters: it supplies variance even for a scalar multiple of P, rather than fixing the transfer norm on the entire rare event.

## 4. Full joint quadratic variance

Let A,D be symmetric t-by-t matrices and let B be arbitrary, with all of them annihilating the constant vector on each applicable side. Set

F=Z^T A Z+2Z^T B Y+Y^T D Y.

Conditional on E, Z andY are independent and centered. The pure quadratic terms have zero covariance with each other, and their covariances with the mixed term vanish. The mixed variance is

Var(2Z^T B Y | E)
 =4 tr(C_Z B C_Y B^T),

where C_Z=[t s/((t-1)rho)]P and C_Y=[t v/((t-1)rho)]P.

Applying the previous section with u_Z=t s/rho and u_Y=t v/rho gives

rho Var(Z^T A Z | E)>=2s^2||A||_F^2/rho,

rho Var(Y^T D Y | E)>=2v^2||D||_F^2/rho,

rho Var(2Z^T B Y | E)>=4sv||B||_F^2/rho.

The remaining variance of the conditional mean between E and its complement is nonnegative. Consequently

Var(F)>= (2/rho) [
 s^2||A||_F^2+2sv||B||_F^2+v^2||D||_F^2 ].

This controls all pure, mixed, trace, and trace-contrast quadratic directions. No independence of Z andY outside the conditional event is assumed.

## 5. The variance survives the site-Schur projection

Fix a partition P and a pair polynomial q_f=sum_(i<j)f_ij X_iX_j. Index its2t color populations by u. Put

d_u=sum_(i<j in population u)f_ij,

e_uv=sum_(i in u,j in v)f_ij for u<v.

With C_u the selected count in population u,

E[q_f | P,counts]
 =sum_u d_u (C_u)_2/(m)_2
  +sum_(u<v)e_uv C_u C_v/m^2.

Write C_u=m p+delta_u, with delta_(j,+)=Z_j/2+Y_j and delta_(j,-)=Z_j/2-Y_j. The homogeneous quadratic part is

F_P=sum_u d_u delta_u^2/[m(m-1)]
     +sum_(u<v)e_uv delta_u delta_v/m^2.

Equivalently, its population matrix has diagonal d_u/[m(m-1)] and off-diagonal e_uv/(2m^2). Apply the linear change from delta to(Z,Y), then project each block by P=I-J/t. This yields matrices A_P,B_P,D_P satisfying

F_P=Z^T A_P Z+2Z^T B_P Y+Y^T D_P Y.

The centered F_P is orthogonal to all linear count functions, since every joint count third moment vanishes. It is also orthogonal to every site-linear variable: conditional on the counts, each site's expectation is linear in the counts. Centering F_P separately for each partition also removes any covariance with the partition alone.

For any site-linear correction ell, total variance therefore gives

Var(q_f-ell)>=E_P Var(F_P | P).

Taking the minimum over ell is exactly the genuine pair Schur form f^T S0 f. Hence the preceding frame inequality yields the explicit positive-operator bound

f^T S0 f
 >=(2/rho) E_P [
   s^2||A_P||_F^2+2sv||B_P||_F^2+v^2||D_P||_F^2 ].

This bound holds for every pair coefficient vector f. It is a lower bound for the Schur complement, not merely for an uncentered fourth moment.

## 6. What remains

The displayed lower bound captures quadratic block-count fluctuations. Conditional sampling within the color populations contributes additional nonnegative variance, which has not been discarded from the actual model but is absent from this lower bound.

To close the baseline inequality in quartic-baseline-positivity-reduction.md, these positive contributions must dominate the genuine forbidden-four-set collision operator with a margin of order p^2/r on the color-balanced pair residual space. That domination has not been established here.
