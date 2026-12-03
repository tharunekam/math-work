# A death process for Wästlund's assignment transform

This derivation is over rational functions of the transform argument. The identification with the assignment problem uses Wästlund's Theorem 8, equation (41). The all-size zero-free bound remains open here.

Fix integers \(1\le k\le m,n\), write \(h_i=n-k+i\), and let \(L_{ij}(t)\) be the triangular array in equation (41). It starts with \(L_{00}=1\) and ends with \(L_{kk}=F_{k,m,n}\). For \(0\le j\le i\), its recurrence can be written
\[
 [m-j-(i-j)t/h_i]L_{ij}
 =L_{i-1,j}+(m-j)L_{i-1,j-1}
  +(m-j)(i-j+1)t L_{i,j-1}/h_i
\]
with off-triangle inputs zero. For \(m>k\) all factors used below are nonzero. The boundary \(m=k\) receives a separate argument.

Set \(c_j=(m-1)(m-2)\cdots(m-j)\), with \(c_0=1\). Put
\[
 P_i(X)=\sum_{j=0}^{i}L_{ij}X^j/c_j,\qquad D=X\,d/dX,\qquad \tau_i=t/h_i.
\]
Comparing coefficients gives
\[
 [(m-D)-\tau_i(1+X)(i-D)]P_i=(1+X)P_{i-1}.
\]
The degree \(i+1\) coefficient introduced by multiplication on the left vanishes because \((i-D)X^i=0\). Reverse each polynomial, \(G_i(X)=X^i P_i(1/X)\), to obtain
\[
 (m-i)G_i +[(1-\tau_i)X-\tau_i]G'_i=(1+X)G_{i-1}.
\]
In this representation \(F_{k,m,n}=c_kG_k(0)\). Translation gives a particularly simple form. Let \(H_i(Y)=G_i(Y-1)\) and \(b_{ij}=c_i[Y^j]H_i\). Then \(H_0=1\), \(F=\sum_j b_{kj}\), and
\[
 \boxed{
 [\nu_i+j-jt/h_i]b_{ij}=
 \nu_i b_{i-1,j-1}+(j+1)b_{i,j+1},\qquad \nu_i=m-i.}
\]
Within each row, solve from \(j=i\) downward. The upper boundary is \(b_{i,i+1}=0\).

## Probabilistic meaning

At the beginning of stage \(i\), add one new particle to the old survivors. Each live particle has independent rate-one exponential residual life. Run this death process until an independent exponential clock of rate \(\nu_i\) rings. Accumulate an amount \(j/h_i\) per unit time while \(j\) particles are alive. Hold surviving particles for the next stage, with the accumulated cost carried forward. The row entry \(b_{ij}\) is the transform of the accumulated cost restricted to exactly \(j\) survivors at the end of stage \(i\).

To verify the recurrence, inject the previous end law into state \(j+1\) after the birth. For the discounted occupation transform \(U_j\) in state \(j\), the scalar first-event equation reads
\[
 (\nu_i+j-jt/h_i)U_j=b_{i-1,j-1}+(j+1)U_{j+1}.
\]
Multiplying by \(\nu_i\) gives the endpoint transform. Conditional on all external stage horizons, particles have independent lifetimes and the total cost is a sum of their separate contributions. Averaging over the horizons can still create complex cancellations.

When \(m=k\), use an infinite final horizon. With \(j\) old survivors and one new arrival, the final integrated population divided by \(n\) is the sum of \(j+1\) independent rate-one lifetimes divided by \(n\). Hence
\[
 F_{k,k,n}(t)=\sum_{j=0}^{k-1} b_{k-1,j}(t) (1-t/n)^{-(j+1)}.
\]
For an algebraic endpoint justification, hold \(k,n\) fixed and regard the identity in \(m\) as rational. All infinitely many integers \(m>k\) satisfy it. For each real \(t<0\), take \(m\downarrow k\). Equation (41) is continuous at that point because every denominator \(m-j\) in an actual divided term has \(j<i\le k\). For the queue formula the final time may be coupled as \(E/(m-k)\) for an independent unit exponential \(E\). It tends almost surely to infinity, and the final transform is bounded by one. The earlier finite row coefficients are continuous in \(m\). Equality for all negative \(t\) gives equality of the rational functions and thus the continuation to the disk.

Conditional on the discrete succession of births and deaths, holding times are independent. In state \((i,j)\) they have rate \(m-i+j\) with cost rate \(j/h_i\). Thus the transform is a positive mixture of finite products of factors \((1-\alpha_{ij}u)^{-1}\), for \(u=kt/(mn)\) and
\[
 \alpha_{ij}=\frac{mn\,j}{k(m-i+j)(n-k+i)}\in[0,1].
\]
For \(m=i=k, j=0\) the process is absorbed and that state contributes no factor. To see the bound, for fixed \(i\) first maximize \(j/(m-i+j)\) at \(j=i\). Then use \(ni\le k(n-k+i)\), equivalent to \((k-i)(n-k)\ge0\). This bounds all poles; a positive mixture of different products does not alone bound its zeros.

## A rank-one compression governing the zeros

An independent finite matrix expression follows directly from the original array. List all states \((i,j)\) in row order, let \(s=(k,k)\), set \(R=mn/k\), and set \(u=t/R\). Write (41) without its diagonal denominators as \(L=e_{00}+K L+uT L\). Here \(K\) holds the constant predecessor coefficients, and \(T\) holds the two coefficients proportional to \(u\), including the diagonal. In particular, \(K\) is strictly lower triangular, \(T\) is lower triangular, and all their entries are nonnegative. Set \(c=(I-K)^{-1}e_{00}\) and \(S=\operatorname{diag}(c)\). Every \(c_{ij}>0\) and \(c_s=1\). Then
\[
 A=S^{-1}(I-K)^{-1}TS,
 \qquad F(Ru)=e_s^T(I-uA)^{-1}{\bf 1}.
\]
The diagonal entries of \(A\) are \(R(i-j)/[(m-j)(n-k+i)]\) where applicable and zero where \(i=j\). They belong to \([0,1]\). Hence the denominator \(\det(I-uA)\) is nonzero when \(|u|<1\).

Let \(B_{vw}=A_{vw}-A_{sw}\) for \(v,w\ne s\). In coordinates \(y_v=x_v-x_s\), \(y_s=x_s\), the constant vector becomes the last basis vector and the terminal functional remains its coordinate. The upper-left block of the conjugated operator is exactly \(B\). The diagonal entry formula for the inverse gives
\[
 \boxed{ F(Ru)=\frac{\det(I-uB)}{\det(I-uA)}. }
\]
Thus the all-size conjecture is equivalent to \(\rho(B)\le1\). Elementwise absolute-value bounds lose essential cancellations. For \(k=m=n=2\), the numerical spectral radii of \(B\) and its entrywise absolute value are \(1/2\) and \(3/2\). These values are exact by direct calculation from the displayed recurrence. A uniform operator norm, combinatorial argument controlling the characteristic polynomial, or other stability argument is still required.

## Exact checks

Run `python queue/death-process-check.py` from the project directory. It compares the new recurrence with an independent implementation of (41) at rational arguments. The saved output records 2,448 exact equalities with 304 boundary cases. Floating-point eigenvalues from `spectrum-probe.py` are exploratory only.
