# Auxiliary-field zeros approach each interior point of the square negative radius

Fix \(0<A<1\). In the square endpoint family with \(n=k\), \(S=\{1\}\), and \(\nu=0\), there are real fields \(s_1(k)\in(0,1)\), \(s_l=1\) for \(l>1\), and complex points
\[
 u_k=-A+i\frac{\pi+o(1)}{\log k},\qquad
 s_1(k)\asymp k^{A-1},
\]
where the auxiliary partition vanishes. Therefore a uniform complex tube about \(-A\) cannot extend the simultaneous nonvanishing inductive assertion of SATURATED_NEGATIVE_FIELD_INTERPOLATION.md to square boards at every field, even for a single label. The physical transform has all labels present and every field equal to 1. This obstruction concerns only the larger inductive family.

## Single label

Let \(b_j(u)=(1-u)j/(j-uk)\), \(p_j=b_j-b_{j-1}\) for \(j>1\), and \(q_l=l(k-l)/(l-uk)\). After dividing by the nonzero empty partition, the singleton partition equals
\[
   b_1+s_1 S_k(u),\qquad
 S_k(u)=\sum_{j=2}^k p_j(u)D_j(u),\qquad
 D_j=\prod_{l=1}^{j-1}\frac{q_l}{q_l+1}.
\]
Every nonempty interval includes site 1. We will show, uniformly for \(u\) in a sufficiently small closed disk around \(-A\),
\[
 k^{-u} S_k(u)\longrightarrow C(u)
 =\Gamma(1-u)(1-u)(-u)\int_0^1
      \frac{x^u(1-x)^{1-u}}{(x-u)^2}\,dx.                              \tag{1}
\]
The powers of positive reals use the real logarithm. The limit is continuous and strictly positive at \(-A\).

Choose the disk inside \(-1<\Re u<0\). Write \(\alpha=\alpha_k(u)\) for the bounded root of \(\alpha(k+1-\alpha)=uk\); equivalently take the square root near \(k+1\) in the quadratic formula. Uniformly on the disk, \(\alpha=u+O(k^{-1})\). Factoring \(l(k-l)+l-uk=(l-\alpha)(k+1-\alpha-l)\) gives exactly
\[
 D_j=
 \frac{\Gamma(j)\Gamma(1-\alpha)}{\Gamma(j-\alpha)}
 \frac{\Gamma(k)\Gamma(k-j+2-\alpha)}
      {\Gamma(k-j+1)\Gamma(k+1-\alpha)}.                                \tag{2}
\]
For \(x=j/k\) in a compact subset of \((0,1)\), the uniform gamma-ratio asymptotic from Stirling's formula gives \(k^{-u}D_j=\Gamma(1-u)x^u(1-x)^{1-u}+o(1)\), uniformly on the chosen \(u\) disk. Likewise \(k p_j=(1-u)(-u)k^2/[(j-uk)(j-1-uk)]\) tends uniformly to \((1-u)(-u)/(x-u)^2\).

To check endpoints in the Riemann sums, choose \(A'\in(A,1)\) with \(\Re u>-A'\) throughout the disk. The bounded-shift gamma-ratio estimate in (2), valid also for bounded positive integer arguments after increasing its constant, gives
\[
 |k^{-u}D_j|\le C_1 (j/k)^{\Re u}((k-j+1)/k)^{1-\Re u}
                  \le C_1(j/k)^{-A'} .
\]
Indeed \(j^{\Re\alpha}(k-j+1)^{1-\Re\alpha} k^{\Re\alpha-1} k^{-\Re u}\) is the initial bound, and replacing \(\Re\alpha\) by \(\Re u\) in these powers costs a bounded \(e^{O(\log k/k)}\). Also \(|kp_j|\) is uniformly bounded since \(\Re u\) is bounded away from zero. The initial tail \(j/k\le\epsilon\) has averaged bound \(O(\epsilon^{1-A'})\) by comparison with the integral of \(x^{-A'}\). The last tail \(j/k\ge1-\epsilon\) has limsup averaged bound \(O(\epsilon)\). These bounds prove (1).

## Exact cancellation by one real field

Since \(b_1=(1-u)/(1-uk)\), (1) gives
\[
   \frac{S_k(u)}{b_1(u)}=k^{1+u}\bigl(H(u)+o(1)\bigr),\qquad
   H(u)=\frac{-u}{1-u}C(u),\qquad H(-A)>0 .
\]
For \(u=-A+it/\log k\), define \(V_k(t)=k^{A-1}S_k(u)/b_1(u)\). Uniformly on \(3\pi/4\le t\le5\pi/4\), we have \(V_k(t)\to H(-A)e^{it}\). For all sufficiently large \(k\) the real part is negative throughout this interval, while the imaginary parts at its two endpoints have opposite signs. Continuity supplies \(t_k\) inside the interval with \(V_k(t_k)<0\) real. Uniform convergence implies \(t_k\to\pi\), the unique zero of the limiting imaginary part there. Choose \(s_1(k)=-k^{A-1}/V_k(t_k)\); it lies in \((0,1)\) eventually and gives exact zero of the singleton partition. This proves the assertion.
