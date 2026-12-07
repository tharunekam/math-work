# Extending the balanced physical zero-free region past the imaginary diameter

Let \(C_k\) be the minimum cost of a size-\(k\) matching on a \(2k\times2k\) board of independent rate-one exponential entries. Write \(F_k(u)=\mathbb E e^{4kuC_k}\) and \(v=2u\). There is a finite rank threshold above which the physical transform is nonzero on the entire closed region
\[
             |u|\le 1,\qquad \Re u\le 320/1049.
\]
The part with \(\Re u\le0\) is the established physical left half disk. The threshold is existential. The original zero-free assertion for all boards and all ranks remains open.

Use the exact ordered gap formula, the physical left half disk estimates and the joint scalar and empirical Gaussian lemma (commits 46873388aea7a21694718bd622cbcf3200b6e795 and 19528c8c98cf3ddfb679b12771544b81e6028707 for the gap and Gaussian results). It suffices to count zeros inside the region bounded by the imaginary diameter, the two short arcs of \(|v|=2\) and the vertical chord \(\Re v=640/1049\). The new upper arc is
\[
 v(t)=\frac{4t+2i(1-t^2)}{1+t^2},\qquad 0\le t\le5/32,
\]
and its endpoint is \((640+1998i)/1049\). Conjugation handles the lower boundary. The physical transform is holomorphic in \(\Re v<2\), by the real positive cutoff or the finite gap formula and its bounds below.

## Rotation and the infinite tails

Let \(T_* = \int_0^1\beta(r)dr\) be the complex saddle cutoff, and integrate on \(T=zT_*\), \(z>0\). The straight inner labels suffice for rotating the outer ray. On a straight path parametrized by \(ch\), with \(a=\Re c>0\), the empirical stage is \(X\in[1/2,1]\). The integrating factor
\[
 W(h)=\exp\int_0^h (X-v)c\,ds,qquad
 L(h)=1+\int_0^h cX(s)W(s)ds
\]
gives \(J=L/W\). The inverse \(W\)'s cancel the physical pair interaction exactly. Including the outer factor the ordered integrand before the label Jacobians is \(\exp[-kcz+(v-1)c\sum_i h_i]\prod_i L(h_i)\). The full absolute integral is at most
\[
 \bigl[|c|z(1+|c|z)\exp(-z\,\min\{\Re c,\Re((2-v)c)\})\bigr]^k.
\]
Indeed \(|W(h)|\le e^{-\Re((v-1)c)h}\), and integrating the resulting product on the labelled cube gives the bound, including the label Jacobians. The cone \(\Re c>0,\ \Re((2-v)c)>0\) is convex and contains both the original positive direction and the verified \(T_*\). It permits rotation through the smaller angle between them, uniformly on each compact spectral cell. The bound tends to zero at the origin as \(O_k(z^k)\). At infinity it gives an integrable exponential and allows the circular arc to be discarded. See the companion complementary-gauge proof for the sharper one-site bound.

For \(z\ge16\) we may use that same straight inner path at each fixed cutoff, since ordered entire primitives make the inner integral independent of its path. Put \(\gamma=\min(\Re T_*,\Re((2-v)T_*))\). The checker verifies \(16\gamma>2\) and strict separation below the saddle action at 16. The large-scale upper rate decreases with derivative at most \(-\gamma+2/z\). For \(z\le1/16\) the curved path with differential \(b=z\beta\) gives \(|\widehat J|\le(1+zL)e^{zL(1+|v|)}\) for \(L=\int|\beta|\), by the linear ODE. The interaction and outer exponent cost at most one since \(\Re \beta>0\), as verified on the finite shells. This proves the small-scale bound \(\log[zL(1+zL)]+zL(1+|v|)\), which the checker compares at its upper endpoint.

## Relative ages and the empirical quadratic bound

Use the saddle quantile parameter \(r\in[0,1]\). Let \(A=1-r\), \(X=(1+A)/2\), and \(e=A_k-A\) where \(A_k\) is the empirical survival of the independent uniform labels. Write \(d=\|e\|_\infty\). Let \(J,\widehat J\) solve the age equation of the left proof with spatial field \(X\) and \(X+e/2\), respectively, and initial value 1. Whenever the reference age is nonzero define
\[
 q=\widehat J/J-1,\quad \lambda=bX/J,\quad g=b(1/J-1)/2,
 \qquad A_1'=-\lambda A_1+g e,\quad A_1(0)=0.
\]
Exact division of the two ODEs gives \(q'=-(\lambda+be/2)q+ge\). Thus \(q-A_1\) transports with the perturbed rate and source \(-be A_1/2\). Let \(B_L,B_R,D\) start at zero and solve the scalar equations
\[
 B_L'=-\rho_L B_L+|g|,\quad
 B_R'=-\rho_R B_R+|g|,\quad
 D'=-\rho_R D+|b|B_L/2,
\]
where \(\rho_L=\Re\lambda\) and \(\rho_R=\rho_L+\min(-A\Re b,(1-A)\Re b)/2\). Then \(|A_1|\le B_L d,\ |q|\le B_R d,\ |q-A_1|\le Dd^2\).

Apply \(|1+q|\le e^{\Re q+|q|^2/2}\) to each empirical age factor. Splitting the empirical integral of \(A_1\) into its reference and centered parts and applying integration by parts gives \(\int e\Re A_1'=\int\Re g\,e^2-\int e\Re(\lambda A_1)\). The quadratic part of the original exterior interaction is \(\int(\Re b)e^2/2\), so these two real diagonal contributions combine before taking upper bounds. The same scalar action \(H\) and first-variation field \(\psi_z\) as in the left proof now give, for every sample,
\[
 \exp\!\left(kH(z)+kd\int|\psi_z'|+k C(z)d^2\right),\quad
 C(z)=\tfrac12\int[\Re(b/J)]_++\int |\lambda| B_L+\sup_r\left(D+B_R^2/2\right).
\]
The sign of either damping rate is immaterial. The sample product itself may vanish.

On \([5/8,1]\cup[1,211/128]\), enclose on each equal-width scalar cell \(j\), in order outward from 1, \(C_j\), \(V_j=\sup_z\int\Re[J_{zz}/J-(J_z/J)^2]\), and \(M_j=\sup_z\int|\partial_z\psi_z'|\). The zero first variations at \(z=1\) come from the complex physical saddle. For any point of cell \(j\), set \(\overline V_j=\max_{h\le j}V_h\). An upper bound \(\overline M_j\) on \(\int|\psi_z'|/|z-1|\) is the larger of the two prefix averages of the positive \(M_h\)'s terminating just before and just after that cell, with the first cell using its own value. Indeed a partly traversed last cell gives a fractional linear average, monotone in the traversed fraction. The saddle action satisfies
\[
 H(z)-H(1)\le -(a_0-\overline V_j/2)(z-1)^2.
\]
Here \(a_0=1/2\) on the smaller scales and \((h-1-\log h)/(h-1)^2\) on the larger ones, with \(h=211/128\). Verify on every cell
\[
 C_j<2,qquad a_0-\overline V_j/2-\overline M_j^2/[4(2-C_j)]>0.
\]
A finite cover and completing the square give uniform Gaussian domination and strict exponential separation on closed central-window subsets away from one. Near one the two adjacent cells may have different constants. Each gives the required completed-square estimate, so take the lesser scalar decay and the larger resulting bridge coefficient, which is still strictly below two. The Dvoretzky–Kiefer–Wolfowitz and joint Gaussian arguments then apply.

On the complementary bounded shells \([1/16,5/8]\) and \([211/128,16]\) the same one-pair comparison as in the left proof applies, including the even-rank and odd-rank corrections. The reference age uses \(c=3/4\) and the error rate is \(\rho=\min_{a\in[1/2,1]}\Re((a-v)b)\). Negative \(\rho\) is allowed on these shells. For every scalar recurrence with a lower damping bound \(\rho\) in a spatial cell of width \(\Delta\), use an upper bound \(E\) on \(e^{-\rho\Delta}\) for old contributions and \(\max(1,E)\) on the new inhomogeneity. For \(\rho\ge0\) take \(E=1/(1+\rho\Delta)\) with outward rounding. For \(\rho<0\) use the verified disk exponential. This covers all partial cell lengths as well as the completed update.

## Saddle branch, directed calculations and winding

The checker uses the left proof's old preconditioned map, restricted to its verified local contraction balls about spatial piecewise constant trials. Even on the right side these particular boxes are valid because their residual and derivative estimates are tested directly. It verifies \(\|q_*\|_\infty<4\) in the pressure notation \(q_*=(y-x)/[x(1/2-x)]\), distinct from the relative age above. It also verifies \(\Re E(0)>0\). The independent pressure rectangle certificate, if used, covers \(0\le\Re v\le5/8,\ |\Im v|\le2\) and proves uniqueness among all solutions in the ball of radius four. Alternatively, the physical checker links its own local solutions along the arc and then down the vertical chord. At the first endpoint its small solution lies in the known uniqueness ball on the imaginary diameter. Each subsequent small solution enclosure from the previous box lies inside a larger verified uniqueness ball of the next box at their common endpoint. At the real endpoint the last enclosure lies inside the complex conjugate uniqueness ball. Analytic uniqueness and conjugation therefore close the loop with the original imaginary-diameter branch. The actions and their vanishing first variations continue along this boundary. The saddle action has a continuous, single-valued boundary value from the explicit formula
\[
 \Phi_*=-T_*-\log E(0)-\tfrac12\int_0^1\beta A(1-2y(r/2))dr .
\]
Both \(T_*\) and the normalization are nonzero and have zero winding. The trace-norm Gaussian determinant homotopy gives a nonzero limiting prefactor with zero winding, as in the joint lemma. Thus the physical boundary winding is zero and the argument principle proves the conclusion including the boundary, for sufficiently large \(k\).

The directed implementation uses the binary64 guard, transcendental enclosures, residual-and-derivative saddle certification and floating-point exception checks of the left physical verifier. For \(|\Im v_{\rm centre}|>0.8\) it propagates \(J-X/(X-v)\) as in that verifier. On the other cells use
\[
 J(r)-1=v\int_0^r z\beta(s)\exp\!\left(-z\int_s^r\beta(X-v)\right)ds.
\]
Differentiating this integrand twice multiplies the base kernel \(v\beta(s)e^{-zG}\) by \(1-zG\) and \(zG^2-2G\), respectively. These formulas avoid division by \(X-v\) near the positive real axis. The constant reference ages on the exterior shells similarly use the integral form when \(|3/4-v|\) could be small.

Compile and run in the same directory with
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_outer_cert.cpp -o dense_right_outer_cert
python dense_right_cover.py
~~~
All spatial cells have width \(1/2048\). On the arc the spectral enclosure radius is \((5/16)\Delta t\) when its driver parameter ranges from 0 to 1; this uses \(|v'(t)|\le4\) in the original arc parameter. The vertical radius is \((999/1049)\Delta t\). The driver checks exact dyadic coverage of the arc, chord and diameter before doing the separate branch-overlap calculation. Lower and upper directions are conjugates. All comparisons use the actual strict outward inequalities and debit an additional \(10^{-5}\) from each final saddle and tail margin.


The replay accepted 480 closed cells after 620 attempts. There were 32 pressure-only diameter cells, 152 arc cells and 296 chord cells. The minimum Gaussian margin was greater than 0.05530, the minimum tail margin was greater than 0.00002342, and the minimum rotation-cone margin was greater than 0.6750. All Gaussian and tail minima already include the extra debit. The minimum branch-containment slack was greater than 0.4520.
