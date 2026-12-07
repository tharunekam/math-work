# The natural permanent approaches its continuum limit from above

Let \(H_n,\ F_\infty,\ S,\ B,\ w,\ g,\ L=1/2,\ s=g(L),\ a=g(0)\) have the meanings in natural-path-limit.md (tree 5a9b169ab81c02f80b23b9e044535db82114f350). There is a numerical constant \(\kappa>0\) for which
\[
 H_n=F_\infty\big(1+\kappa/n+O(n^{-2})\big).
\]
The directed-arithmetic enclosures are \(0.023097\le\kappa\le0.110877\) at 512 cells and \(0.045003\le\kappa\le0.088933\) at 1,024 cells. Thus \(H_n>F_\infty\) for every sufficiently large \(n\). The theorem gives neither a numerical onset nor monotonicity between successive \(H_n\).

## Second-order convergence of the discrete determinant

Write \(x_i=(i-\tfrac12)/n-L,\ b_i=w(x_i)\). The composite midpoint rule on an interval of length 1 has error bounded by \(C n^{-2}\operatorname{TV}(f')\) if \(f'\) has bounded variation. On each cell subtract an affine function with a slope chosen between the left and right extremes of \(f'\), integrate the pointwise error, and sum the variation; a universal \(C=1\) suffices. For \(f(y)=w(x_i)|x_i-y|w(y)\) this variation is bounded uniformly, since \(w\) is positive and smooth on the fixed interval and the absolute value has one kink. The trial matrix \(W_{ij}=b_i b_j|x_i-x_j|/n\) therefore has row sums \(r_i=1+O(n^{-2})\), uniformly in \(i\).

Its normalized rows \(P_{ij}=W_{ij}/r_i\) have overlap \(\sum_k\min(P_{ik},P_{jk})\ge\alpha>0\) uniformly in \(i,j\) and all sufficiently large \(n\). For instance exclude sites within \(1/16\) of either \(x_i\) or \(x_j\); at least half the sites remain for all large \(n\), with both distances at least \(1/16\). The limiting scale has positive minimum. For \(v_i=(nU_{ii})/b_i\), let \(m=\min v_i,\ M=\max v_i,\ R_0=r_{\max}/r_{\min}\). Stochasticity gives \(1/r_{\max}\le Mm\le1/r_{\min}\). Comparing the normalized rows at indices of \(m,M\) and using overlap yields
\[
 1/(m r_{\max})-1/(M r_{\min})\le(1-\alpha)(M-m).
\]
After multiplication by \(Mm\), \(M/m\le \alpha R_0/(1-R_0(1-\alpha))=1+O(n^{-2})\). The product bound then gives \(v_i=1+O(n^{-2})\) uniformly.

The entire finite determinants \(d_n(z)=\det(I-zS_n)\) and their first derivatives now approach the limiting \(d(z)\) on any fixed compact set with error \(O(n^{-2})\). For details consider the coefficient of order \(j\) as a \(j\)-dimensional midpoint sum of the principal-kernel determinant. With exact sampled \(w\), view the integrand as the product of \(w(t_i)^2\) times \(\det[|t_i-t_k|]\). As one variable varies there are at most \(j-1\) kinks. Away from them the one varying row and column are affine, with zero diagonal. Their derivatives have entries of absolute value at most one; the second derivative uses at most twice the determinant with both differentiated. Hadamard bounds the function, its first derivative and its second derivative on each smooth part by \(C^j (j+1)^2 j^{j/2}\), for an absolute \(C\) allowing the bounded \(w,w',w''\). Including the \(j-1\) jumps bounds the variation of the derivative by the same estimate times \(2j+1\). Replace one integral at a time by its midpoint sum and divide by \(j!\). The resulting bounds and their first \(z\)-derivatives are summable on compact sets. For \(j>n\) the midpoint sums are zero (two equal sites). For \(j\le n\) replacing \(b_i\) by the actual finite scale multiplies each integrand by a product of \(2j\) factors \(1+O(n^{-2})\), hence changes it by at most \(Cj/n^2\) times the same Hadamard majorant. The characteristic identity from natural-path-limit.md gives
\[
 F_n=\det(I-B_n^2)^{-1/2}=F_\infty+O(n^{-2}).
\]

## Limit of the first correction

Write \(E=B^2(I-B^2)^{-1},\ R=B(I-B^2)^{-1},\ e(t)=E(t,t)\), with letters now denoting continuum kernels. In uniform-second-order.md substitute the finite \(B_n\) and pass to the limit in the coefficient multiplied by \(n\). This gives
\[
 \kappa=\operatorname{tr}(E^2)+\tfrac12[(\operatorname{tr}E)^2+\operatorname{tr}E]
 -\tfrac32\int e^2-\iint e(t)(E+R)(t,u)e(u)\,dt\,du
 -\tfrac23\iint (E(t,u)^3+R(t,u)^3)\,dt\,du .
\]
The error in this coefficient is \(O(1/n)\). Indeed, the finite embedded kernels differ from \(B\) uniformly by \(O(1/n)\), using the scale result above and the Lipschitz bound for the distance kernel. Both sets of operators have norm at most a fixed \(\beta<1\), and their row and column \(L^2\)-norms are bounded uniformly. To compare \(j\)-th powers, telescope the difference. For a summand with one factor \(\Delta=B_n-B\) and at least one power on each side, the kernel is bounded by \(C\beta^{j-3}\|\Delta\|_{\rm op}\) by row/column Cauchy–Schwarz. When \(\Delta\) is an end factor use \(\|\Delta\|_{\infty,\rm kernel}=O(1/n)\) and the \(L^2\) bound from the remaining powers, obtaining \(C\beta^{j-2}/n\) for \(j\ge2\). Thus both geometric resolvents have uniform kernel error \(O(1/n)\), including on the diagonal with these actual representatives. All displayed integrals and traces are bounded polynomials in those kernels. The step-kernel normalizations are exact: for instance \(e_n(x)=n(E_n)_{ii}\) on cell \(i\) and \(\int e_n^2=n\sum_i(E_n)_{ii}^2\). This proves the expansion and the stated second-order error.

## Explicit continuum kernels

Put \(I(t)=\int_0^t w(u)^2du,\ l(t)=g'(t)/g(t),\ d(t)=1-tl(t)\) for \(0\le t\le L\), and \(\eta=1/(I(L)+1/(2s^2))\). Let \(P=E+R=(I-B)^{-1}-I\), \(Q=E-R=(I+B)^{-1}-I\). The parity kernels on \([0,L]\) are displayed below. In each expression \(b=\min(t,u),\ c=\max(t,u)\). Denote uniform half-interval averaging of a function of either argument by a bar, normalized so the average of one is one. Double centering means subtracting both single averages and adding the global double average.
\[
\begin{aligned}
 P_{\rm even}(t,u)&=1-d(b)l(c)+2(2s^2-1)d(t)d(u),\\
 P_{\rm odd}(t,u)&=l(b)[1+(L-c)l(c)],\\
 Q_{\rm even}(t,u)&=\text{double centering of }|I(t)-I(u)|,\\
 Q_{\rm odd}(t,u)&=-2[I(b)-\eta I(t)I(u)] .
\end{aligned}
\]
The half-interval kernels are with respect to \(du\). Given parity kernels \(T_e,T_o\), the physical kernel at two same-sign arguments is \((T_e+T_o)/2\), and at opposite signs it is \((T_e-T_o)/2\).

To verify the formulas, the integral equation for \((I-zS)^{-1}-I\) has kernel \(2z w(t)G_z(t,u)w(u)\), where \(G_z\) is the Green kernel for \(f''-2zw^2 f\). Even functions have \(f'(0)=0,\ f(L)-L f'(L)=0\); odd functions have \(f(0)=0,\ f'(L)=0\). Given left and right homogeneous solutions \(f,h\), the inverse kernel is \(f(b)h(c)/(fh'-f'h)\), from its unit derivative jump. For \(P\) use \(z=-1\) and add one to the even half kernel to undo the stochastic constant eigenvalue. The left solutions are \(c_-=(g-tg')/a,\ s_-=ag'/2\), with Wronskian one. The right even solution is \(s_- - a^2(2s^2-1)c_-\); the right odd solution is \(c_-+s_-/a^2\). Substitution gives the first two formulas.

For the odd part of \(Q\) use \(z=1\) with \(c_+=g/a,\ s_+=a g I(t)\) and right solution \(c_+-(c_+'(L)/s_+'(L))s_+\). For the even part the operator is singular on the constant input in the original stochastic coordinates. On even mean-zero inputs the Volterra particular solution obtained from the left initial data has kernel \(2w(t)w(u)(s_+(t)c_+(u)-c_+(t)s_+(u)){\bf1}_{u\le t}=2(I(t)-I(u))_+\). Compatibility with the right boundary follows from the Wronskian and the zero input mean, since \(w c_+=1/a\). The free even homogeneous solution in the stochastic coordinates is constant. Projection onto mean-zero inputs and outputs gives exactly the required centered inverse. The antisymmetric difference \(I(t)-I(u)\) is annihilated by double centering; this leaves the third formula.

## Directed numerical check

Partition the variable \(v=\sqrt{\log(g/a)}\) between \(0\) and \(s\) into equal cells. Then \(g=a e^{v^2}\), \(t=a\int_0^v e^{u^2}du\), \(l=2v/(ae^{v^2})\), \(I=a^{-1}\int_0^v e^{-u^2}du\), and half-interval averaging has density \(2sa e^{v^2}\) on the rescaled interval \(v/s\). The checker bounds the scalar functions on each whole cell with integer Taylor intervals, using the certified \(s\)-bracket from natural-path-limit.md. It then evaluates every one- and two-variable integral by lower and upper sums from those whole-cell enclosures. At diagonal evaluations of \(Q_e(t,t)\) the argument difference is exactly zero; repeated-cell terms in a double integral instead keep its full interval. The checker tracks signed bounds for odd cubes and for the coupling term. Final outward units are \(10^{-6}\). Use `node positive-correction-check.cjs 512` or substitute `1024` for the sharper enclosure. The finite calculations and sign are specific to the natural path matrix.
