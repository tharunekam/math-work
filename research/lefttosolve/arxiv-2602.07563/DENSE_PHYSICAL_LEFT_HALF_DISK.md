# The physical left half disk for sufficiently large balanced boards

Let \(C\) be the minimum size-\(k\) matching cost on a \(2k\times2k\) board of independent rate-one exponentials, and let \(F_k(u)=\mathbb E e^{4kuC}\). There is \(k_0<\infty\) such that
\[
             F_k(u)\ne0\qquad(k\ge k_0,\quad \Re u\le0,\ |u|\le1).
\]
The assertion concerns the literal physical transform, including the outer cutoff integration. It gives no numerical \(k_0\). The other half disk, small remaining ranks and other board shapes are outside the assertion.

Write \(v=2u\) and \(\Gamma=\partial\{\Re v\le0,\ |v|\le2\}\). We verify all quantitative hypotheses in DENSE_JOINT_GAUSSIAN_OUTER_LIFT.md (immutable 19528c8c98cf3ddfb679b12771544b81e6028707), using the complex pressure branch of DENSE_LIMIT_LEFT_HALF_DISK.md (5271a5b8891e606c17439d7ce705af8e4fede0e8) and the exact gaps of DENSE_INDEPENDENT_GAPS_AND_CUTOFF_TAILS.md (46873388aea7a21694718bd622cbcf3200b6e795). The Gaussian lemma then gives the stated zero count by the argument principle.

## The contour and its real modulus estimate

With the pressure coordinate \(x=r/2\), \(0\le r\le1\), use \(\beta(r)=1/[2Y(x)E(x)]\) and \(T_*=\int_0^1\beta(r)dr\). The outer cutoff is \(zT_*\), \(z>0\), and the inner label curve has differential \(b(r)dr=z\beta(r)dr\). For ordered samples \(r_1,\ldots,r_k\) from real uniform measure put \(\pi_k=k^{-1}\sum\delta_{r_i}\), \(A_k(r)=\pi_k([r,1]),\ A(r)=1-r,\ e=A_k-A,\ d=\|e\|_\infty\). Put \(X=(1+A)/2,\ \widehat X=X+e/2\). Define the age ODEs with initial condition one
\[
       J'=b[X-(X-v)J],\qquad
       \widehat J'=b[\widehat X-(\widehat X-v)\widehat J].
\]
The exact integrand in the scalar integral relative to iid uniform labels has modulus
\[
 \exp\left[-k\Re(zT_*)-\frac k2\int(\Re b)A_k(1-A_k)\,dr\right]
             \prod_{i=1}^k |b(r_i)\widehat J(r_i)|.                    \tag{1}
\]
This follows from the ordered-gap formula on first integrating the \(V_i\). Within any fixed ordering the integrand is entire in the ordered times. An iterated integral of an entire function on ordered coordinates along one curve from 0 to \(T\) depends only on its endpoints, by successive one-variable entire primitives. This proves the inner deformation for each finite \(k\). For the outer rotation the checker proves \(\Re T_*>0\) and \(\min_{1/2\le a\le1}\Re[(a-v)T_*]>0\). These strict ray properties also hold on the original positive ray. On the intervening compact arc of unit directions the real parts remain positive, by convexity of these half-plane cones. For a straight inner ray (2) in the gap note bounds every age by an absolute constant on this arc, via exponential damping in the radial distance. The scalar factor \(e^{-k\Re T}\) then dominates the polynomial Jacobian on distant circles. Near zero the \(k\) label Jacobians give \(O_k(|T|^k)\). The external normalization for the deformed integral is \(kT_*\prod_{s=1}^k R_s/k!\), where \(R_s=k+s(1-(1+s/k)/2)\), by dividing the physical gap integral by its value at zero.

Let \(H(z)\) be the per-label real log of (1) after replacing \(\pi_k,A_k,\widehat J\) throughout by the uniform measure, \(A,J\). Write \(H_*=H(1)\). The true complex saddle has zero scalar and spatial first variations by (2) of the joint Gaussian note. In particular \(H'(1)=0\), and the real spatial field defined below has \(\psi'_1=0\). An explicit value, used in the tail comparison, is
\[
        H_*=-\Re T_*-\log|E(0)|-\tfrac12\Re\int_0^1\beta A B_*\,dr,
 \qquad B_*(r)=1-2y(r/2).
\]
For a direct check \(J_1=Y/D\), \(\beta J_1=1/(2ED)\), and the time derivative of \(\log(ED)\) is \(X-Y=(A+B_*-1)/2\); integrate in \(r\) by Fubini. This also gives the same expression as the finite one-site saddle prefactor.

For a fixed \(z\) define
\[
 \rho=\min_{a\in[1/2,1]}\Re((a-v)b),\quad
 K(r,s)=e^{-\int_s^r\rho},\quad B(r)=\tfrac12\int_0^r K(r,s)|b(s)(1-J(s))|ds,
 \quad D_1(r)=\tfrac12\int_0^r K(r,s)|b(s)|B(s)ds .
\]
The subscript in \(D_1\) distinguishes this response bound from the pressure field \(D\).
Let \(S'=-(X-v)bS+b e(1-J)/2,\ S(0)=0\). Variation of constants gives
\[
       |\widehat J-J|\le Bd,\qquad |\widehat J-J-S|\le D_1d^2.
\]
For example the second difference has generator \(-(\widehat X-v)b\) and forcing \(-beS/2\), while \(|S|\le Bd\). Where \(|J|>0\), use \(|1+t|\le e^{\Re t+|t|^2/2}\). After integration against \(\pi_k\), the \(\Re(S/J)\) term is integrated against uniform measure plus the centered empirical measure. For the latter integrate by parts using
\[
 (S/J)'=be(1-J)/(2J)-bXS/J^2.
\]
The linear first variation of the full real action is integration of the field \(\psi_z\) against \(\pi_k-dr\), where
\[
 \psi_z(r)=\log|b(r)J(r)|+
   \tfrac12\int_0^r \{\Re[b(1-J)Z]-(\Re b)(1-2A)\}\,ds,\quad
 Z(r)=\int_r^1 \exp[-\int_r^s(X-v)b]\,J(s)^{-1}ds .
\]
Collecting the quadratic terms proves the following upper bound for (1), even if an age vanishes:
\[
 \exp\{k[H(z)+d\int|\psi_z'|+C(z)d^2]\},\quad
 C(z)=\tfrac12\int(\Re b)_+
 +\tfrac12\int[\Re(b(1-J)/J)]_+
 +\int |b|X B/|J|^2+\sup_r[D_1/|J|+B^2/(2|J|^2)].                \tag{2}
\]

## Quantitative descent around the saddle

Use \(\ell=5/8,\ h=107/64\). On each of \([\ell,1]\), \([1,h]\) and on each spectral cell, the checker encloses \(\mathsf C=\sup C(z)\),
\[
 \mathsf V=\sup_z\int\Re\{J_{zz}/J-(J_z/J)^2\}\,dr,\qquad
 \mathsf M=\sup_z\int|\partial_z\psi_z'|\,dr .
\]
Here \(J_z,J_{zz}\) with derivative subscripts denote scalar derivatives, not independent empirical solutions. The distinction from the field subscript in \(\psi_z\) is by context. As \(H''=-1/z^2+\int\Re[J_{zz}/J-(J_z/J)^2]\), stationary cancellation and two integrations give
\[
 H(z)-H_*\le-[a_0-\mathsf V/2](z-1)^2,\qquad
 \int|\psi_z'|\le\mathsf M|z-1|.
\]
Take \(a_0=1/2\) on the left and \(a_0=(h-1-\log h)/(h-1)^2\) on the right. Indeed \((z-1-\log z)/(z-1)^2=\int_0^1(1-s)/(1+s(z-1))^2ds\) decreases in \(z>0\). In combination with (2) the strict verifications are
\[
 \mathsf C<2,\qquad
 a_0-\mathsf V/2-\mathsf M^2/[4(2-\mathsf C)]>0 .
                                                                    \tag{3}
\]
They give the Gaussian majorant required in the joint lemma, using the sharp Dvoretzky–Kiefer–Wolfowitz bound on \(d\). The positive-side and negative-side constants may differ. After completing the square take the smaller scalar decay and larger bridge constant from the two sides; the latter is still strictly below two. If a single triple in a two-sided neighborhood is preferred, continuity of the actual pointwise bounds at \(z=1\), and the strict right-side slack, give it after a small relaxation of the right-side constants. Compactness of each spectral cell makes the resulting neighborhood uniform. Away from the central window but still in \([\ell,h]\), completing the square gives exponential separation.

## The remaining scales, including both infinite and finite tails

The calculation uses the same curved inner contour for all scales. For constant \(c=3/4\) put
\[
  J_c(r)=c/(c-v)+(1-c/(c-v))e^{-z(c-v)\int_0^r\beta},\qquad
  g(r)=|b(r)|\left[|J_c(r)|+
       \tfrac14\int_0^r K(r,s)|b(s)(1-J_c(s))|\,ds\right].
\]
Since \(|\widehat X-c|\le1/4\), variation of constants proves \(|b\widehat J|\le g\) for every empirical sample. Let \(\tau_R(r)=\int_0^r\Re b\); the checker verifies \(\Re b>0\). The integrated exterior interaction is exactly
\[
 \int(\Re b) A_k(1-A_k)\,dr
    =k^{-2}\sum_{i<j}|\tau_R(r_i)-\tau_R(r_j)|.
\]
For even \(k\), choose a uniform perfect matching of the labels. Each edge then occurs with probability \(1/(k-1)\). Consequently Jensen applied to the convex exponential bounds the full Boltzmann factor from above by the average of the products over the matched pairs, with each pair factor \(e^{-(1-1/k)|\Delta\tau_R|/2}\). For odd \(k\), choose a uniform monomer and a uniform perfect matching of the others. Each edge has probability \(1/k\); the factor is exactly \(e^{-|\Delta\tau_R|/2}\), and the monomer costs \(\int g\). Thus on bounded \(z\) intervals the upper exponential rate, uniformly in the boundary parameter, is
\[
 -\Re(zT_*)+\tfrac12\log I_2,\qquad
 I_2=\iint g(r)g(s)e^{-|\tau_R(r)-\tau_R(s)|/2}\,dr\,ds.
\]
In the even case the per-label correction is \(O(1/k)\), since \(\sup|\Delta\tau_R|\) is uniformly bounded there. In the odd case the bound is \(I_2^{(k-1)/2}\int g\) before the scalar factor; \(I_2^{1/2}\) has a uniform positive lower bound on the compact scales in use because the continuous \(g\) is positive at zero and \(|\beta(0)|>0\). The same \(O(1/k)\) assertion follows.

The checker bounds this rate strictly below \(H_*\) on \([1/16,\ell]\cup[h,16]\). Put \(L=\int|\beta|,\ L_\infty=\sup|\beta|\), and \(\rho_0=\inf_{r,a}\Re[(a-v)\beta(r)]>0\). For \(z\le1/16\), the age solution in variation-of-constants form gives \(|\widehat J|\le 1+zL\), hence the per-label log is at most \(\log[zL(1+zL)]\), strictly below \(H_*\) even at \(z=1/16\). For \(z\ge16\), \(|\widehat J|\le1+L_\infty/\rho_0\). The upper log bound divided by \(k\) is
\[
 -z\Re T_*+\log[zL(1+L_\infty/\rho_0)] .
\]
At 16 it is strictly below \(H_*\); thereafter its derivative is at most \(1/16-\Re T_*<0\) uniformly by the same test. This gives an integrable exponential tail, including the factor \(O(1/k)\) on integration beyond 16.

## Continuous certificate and reproducibility

Compile and run the two supplied files in the same directory:

~~~sh
c++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off dense_left_outer_cert.cpp -o dense_left_outer_cert
python3 dense_left_cover.py
~~~

The C++ file is immutable b6219bdb858f3e78f1e15a0834672c62f004ec8e and the Python range driver is 1e28f1104f54243ef505ea1796b96c03c9208e0b. The replay environment was Linux x86-64, GCC 14.2.0, glibc 2.41, Python 3.12.16, IEEE binary64 with nearest rounding. On the upper boundary use \(v=2it\) on the diameter and \(v=(-4t+2i(1-t^2))/(1+t^2)\) on the semicircle, \(0\le t\le1\). Their derivative magnitudes are 2 and \(4/(1+t^2)\le4\), respectively. Disks about their midpoint values of radii \(\Delta t\) or \(2\Delta t\) enclose the whole closed parameter cells. Conjugation covers the lower half. The driver verifies exact tiling of both unit intervals with dyadic integer endpoints. All 256 diameter and 512 semicircle initial cells passed with 1024 spatial cells and scalar subdivision parameter 128; no refinements or exclusions were needed. The least reported bounds are greater than 0.0653 in (3), 0.00076 for the outer tail separation and 0.439 for \(\rho_0\). The checker additionally debits \(10^{-5}\) from its final Gaussian and tail margins before testing their signs. All actual pass comparisons use the strict unrounded computed inequalities.

**Saddle enclosure.** The unknown in the global pressure contraction is \(q=(y-x)/[x(1/2-x)]\). On each spatial cell the checker picks a constant trial value by midpoint iteration. Rigorous disk arithmetic on the entire cell bounds the residual of the exact preconditioned map and its derivative on balls about these constants, using exactly the residual-plus-Lipschitz construction of DENSE_FINITE_CONDITIONAL_LEFT_DISK.md. Its lower and upper integration averages on a partial endpoint cell lie in the convex hull of the two adjacent full-cell average disks. The first trial ball passing residual plus radius times derivative strictly below radius and \(\|q\|_\infty<4\) is entirely within the original global uniqueness domain. In particular this obtains disks for every \(\beta(r),T_*,H_*\); the midpoint iteration needs no accuracy hypothesis. The original contraction need only hold on the spectral half disk, even when a parameter enclosure disk extends outside it.

**Ages and their scalar derivatives.** For each moderate \(z\)-cell set \(m=X/(X-v)\). With \(G(r,s)=\int_s^r\beta(X-v)\), the combination \(J-m\) transports from one spatial endpoint to the next by multiplication by \(e^{-zG}\) and addition of \(-\int e^{-zG}m'\), where \(m'=v/[2(X-v)^2]\). Differentiating once and twice in \(z\) multiplies the transport kernel by \(-G\) and \(G^2\). The routine advances all three states using the full-cell disk for \(G\) and encloses partial integrals by multiplying the integrand enclosure by the cell length. Taking the length anywhere in the closed interval from zero to the cell width gives throughout-cell state enclosures. The backward adjoint transports \(Z,\partial_z Z\) with the same kernels and inhomogeneous integral of \(1/J\); all denominators must exclude zero. The derivative of the field appearing in (3) is bounded by integrating the absolute real part of
\[
 \beta\left\{\frac XJ(1-zJ_z/J)-(X-v)
 +\tfrac12[(1-J-zJ_z)Z+z(1-J)\partial_z Z]-(1-2A)/2\right\}.
\]
The \(B,D_1\) upper scalar recursions use \(e^{-\rho\Delta r}\le(1+\rho\Delta r)^{-1}\) on previously accumulated contributions and at most one on new cell contributions. For the pair integral accumulate \(q_i=\Delta r\sup_{\text{cell }i}g\); the diagonal cell square costs \(q_i^2\), and cross-cell contributions use the same decreasing exponential bound at rate \((\inf\Re b)/2\). This encloses continuous simplex integrals, not just point values.

**Rounding.** A complex enclosure stores its center and Euclidean radius. Write \(\epsilon=2^{-53}\). All certified scalar primitive operations use binary64 addition, subtraction, multiplication, division or square root. The magnitude is computed as \(\sqrt{x^2+y^2}\). For a guarded scalar upper bound the code adds \(4\cdot10^{-14}(1+|a|)\); for lower bounds it subtracts this amount. Disk constructors add that guard to the prospective radius also at the magnitude of the center, before rounding the radius upwards. These guards exceed \(300\epsilon\). No floating-point transcendental library result is used as a proof bound. Noncertified complex arithmetic and logarithms in the trial-profile selection produce only the arbitrary piecewise constant trial.

More explicitly a disk product uses radius \((|c_1|+r_1)r_2+r_1|c_2|\). A lower bound \(l\) on \(|c|-r\) is required positive for reciprocals, which use radius \(r/(l|c|)\) with a downward bound on \(|c|\). The reciprocal center is computed as \((x/(x^2+y^2),-y/(x^2+y^2))\). The relative error of a real magnitude or this center is below \(10\epsilon/(1-10\epsilon)\) in magnitude. For complex multiplication the error in either component of the center is bounded by \(4\epsilon |c_1||c_2|/(1-4\epsilon)\) by Cauchy–Schwarz on its two real products. Addition of centers is componentwise correctly rounded; its error is proportional to the magnitude of their sum. These errors are absorbed by the center and radius guards. The prescribed compiler flags prohibit floating contraction and reassociation. The checker rejects non-nearest rounding, fast-math builds, nonfinite final outputs, and any hardware invalid operation, division by zero or overflow during a successful box.

In a guarded compound scalar upper bound every product, quotient and sum of nonnegative terms involves fewer than 30 operations between guards, so its relative upward correction is at most \(30\epsilon/(1-30\epsilon)\), well below the guard. Differences forming disk lower bounds, adjoint fields, quadratic age terms or time/action integrals are guarded by disk arithmetic before use. The scalar signed exceptions are simple endpoint or final bound arithmetic: subtracting nonnegative input bounds, the normalized curvature term \((h-1-\log h)/(h-1)^2\) at the fixed dyadic \(h\), and separation of the real logarithmic rates. Each uses already one-sided operand bounds, exact power-of-two half factors, and a guard on the final result. The final comparison in (3) forms the denominator using successive lower bounds for the difference and product, the squared numerator and quotient with upper bounds, and both final subtractions with lower bounds. Even without this directed calculation, the additional debit \(10^{-5}\) more than covers the final arithmetic on passing cells. The initialization \(\mathsf V\ge-10^{10}\) bounds any passing quotient by \(5.1\cdot10^9\), the subtraction from two is exact by Sterbenz if \(1\le\mathsf C<2\), and otherwise it has relative error at most \(3\epsilon\). Shell endpoints calculated by a short rational interpolation are expanded in both directions by the guard before forming a disk, so rounding cannot open a gap. The scalar exponential bound \(e^{-\rho\Delta}\le1/(1+\rho\Delta)\) only uses nonnegative arithmetic. Absolute underflow errors in the displayed elementary operations are below \(10^{-307}\), absorbed by the absolute part of the guards.

For a complex exponential the center is scaled by a power of two to modulus at most \(1/4\), summed through Taylor degree 18 and squared back by guarded disk multiplications. The initial Taylor remainder is at most \(e^{1/4}(1/4)^{19}/19!<10^{-27}\), and its 18-term rounding accumulation is below the added \(2\cdot10^{-14}\) radius by the absolute Taylor sum \(<1.29\). To account for a radius \(R\), use \(|e^w-1|\le e^R-1\), bounding \(e^R\) by \(1/(1-R)\) after scaling \(R\le1/4\) and squaring upwards. For the scalar logarithm reduce by an exact binary power to \(m\in[3/4,3/2)\), so \(|q|=|(m-1)/(m+1)|\le1/5\). The odd expansion \(2\sum_{j=1,3,\ldots,31}q^j/j\) has tail at most \(2(1/5)^{33}/[33(1-1/25)]\). Its rounding error is bounded by the guard since the absolute sum is less than \(1/2\). The stored \(\log 2\) constant is within \(10^{-16}\), for instance by the same odd series at \(q=1/3\) with 41 terms, and the error budget also scales with the absolute binary exponent.

All integrals outside the central scalar window are now exponentially smaller than \(e^{kH_*}/\sqrt{k}\) after taking absolute values. The joint Gaussian and homotopy in the cited lemma give a nonzero leading coefficient and zero winding on \(\Gamma\). This is the step that turns the verified scalar bounds into the claimed finite physical conclusion.
