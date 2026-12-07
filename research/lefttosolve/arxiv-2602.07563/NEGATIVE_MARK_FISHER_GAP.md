# An explicit curvature gap when both dimensions exceed six fifths of rank

At every real mark $-1\le u<0$, and for every shape $m,n\ge 6k/5$, the normalized physical quantile Hessian at its real maximizer satisfies
\[
 D^2{\cal P}(p)[p b,p b]\le -0.022\int_0^1 b^2 .
\]
The normalization is by relative variation of the positive quantile slope $p=q'$. This gives a shape- and mark-uniform curvature constant on this region. A numerical width for the zero-free complex strip would additionally require quantitative continuation and finite-rank error bounds.

Use the age integral and positive maximizer in [the full-diameter argument](UNIFORMLY_NONSATURATED_FULL_DIAMETER_STRIP.md). Write $h=k/(n-k),\ \tau=k/m,\ \lambda=\tau h,\ v=(1+h)u$, and set
\[
 X_s=\tau+\lambda(1-s),\quad a_s=X_s-v,\quad
 d_s=(1+h(1-s))(1-\tau(1-s)),\quad \ell_s=d_s/a_s.
\]
The exponent at label $z$ is $A_z=\int_0^z a_s p_s\,ds$. The site factor $K_r=e^{A_r}+v\int_0^r p_z e^{A_z}dz$ is a positive mixture $\int e^{A_z}d\mu_r(z)$. The mixing probability has mass $-v/a_0$ at zero, density $-v\lambda/a_z^2$ on $(0,r)$, and mass $X_r/a_r$ at $r$. Indeed $p e^A=(e^A)'/a$, so integration by parts gives these three coefficients. Evaluating at $p=0$ gives total mass one. Let $\eta_r(dz)=e^{A_z}\mu_r(dz)/K_r$.

Differentiating the objective $\int\log p-\int p+(v-h)\int_0^1 (1-s)p_sds+\int\log K_r dr$ yields
\[
 p_s^{-1}=d_s+a_s I_s,\qquad I_s=\int_s^1\mathbb P_{\eta_r}(z<s)dr.
\]
Here $1+(h-v)(1-s)-a_s(1-s)=d_s$. Strict or weak comparison at the moving endpoint gives the same integral for almost every $s$.

For a relative variation $b$, the second derivative is $-\|b\|_2^2+\|Tb\|^2$. At each $r$, $Tb$ is the centered value of $\int_0^z a_s p_s b_s ds$ under $\eta_r$. Its squared norm integrates the conditional second moments in $dr$. For a conditionally centered square-integrable score $\xi_r$ the adjoint is
\[
 (T^*\xi)(s)= -\frac{1}{\ell_s+I_s}\int_s^1 \mathbb E_{\eta_r}[\xi_r\mathbf1_{z<s}]dr .
\]
Write $L=1-s$, $P_r=\mathbb P_{\eta_r}(z<s)$. Conditional Cauchy–Schwarz after centering the indicator, then Cauchy–Schwarz in $r$, bound the square of the last integral by
\[
 \left(\int_s^1 P_r(1-P_r)dr\right)
 \left(\int_s^1\mathbb E_{\eta_r}\xi_r^2dr\right)
 \le I_s(1-I_s/L)\int_s^1\mathbb E_{\eta_r}\xi_r^2dr .
\]
For $L>0,\ell>0,I\ge0$, completing the square in $I$ gives
\[
 \frac{I(L-I)}{L(\ell+I)^2}\le \frac{L}{4\ell(\ell+L)} .
\]
Consequently $\|T\|^2\le\int_0^1(1-s)/[4\ell_s(\ell_s+1-s)]ds$.

With $t=1-s$ one has
\[
 \ell_s=\frac{1-\tau t}{\tau+|u|(1+h)/(1+ht)} .
\]
This decreases as any of $\tau,h,|u|$ increases on the stated range: in particular the derivative of $(1+h)/(1+ht)$ is $(1-t)/(1+ht)^2$. The worst permitted bounds are $\tau=5/6,h=5,|u|=1$. Substitution bounds the integrand by
\[
 f(t)=\frac{t(41+25t)^2}{24(1+5t)(6-5t)(1+11t)} .
\]
On the cell $l=i/64\le t\le r=(i+1)/64$, use its right endpoint in the numerator and use $24(1+5l)(6-5r)(1+11l)$ in the denominator. The resulting 64 rational upper rectangles sum to less than $978/1000$. The Lean theorem [six_fifths_integral](lean/NegativeStripCertificate.lean) proves the bound for the continuous integral and the same file proves the completed-square inequality. The curvature gap follows by Hilbert space duality. The conditional-law and Hessian derivations above are mathematical arguments; the four Lean declarations cover the scalar inequalities and integration step.
