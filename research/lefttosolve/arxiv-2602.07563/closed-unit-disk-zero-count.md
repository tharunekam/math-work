# A subquadratic bound for every zero in the entire conjectured disk

Let \(P\) be the cleared matching numerator in the variable \(u=kz/(mn)\),
normalized by \(P(0)=1\), for any integers \(m,n\ge k\ge2\).
There is an absolute constant \(C\), independent of both dimensions, with
\[
          \#\{\zeta:P(\zeta)=0,\ |\zeta|\le1\}
                \ \le\ C k^{4/3}\log(2k).
\]
Zeros are counted with algebraic multiplicity. The disk here is **closed
and has radius exactly one**; the estimate does not deteriorate as a zero
approaches the boundary. The numerator degree is \(N=k(k-1)/2\), so the
fraction in the disk is \(O(k^{-2/3}\log(2k))\). The full open-disk
conjecture would give zero interior roots at every rank; the present result
permits a growing number of such roots.

## Radial and angular constraints at the tangent point

Write \(\lambda=1/\zeta\), and use the paired roots \(w,1/w\) of
\((1+w)^2-4\lambda w\) from the [slit-plane proof](limiting-spectral-law.md).
For either one put \(g=|\log|w||\) and let \(\theta=\arg(w)\in[-\pi,\pi]\).
Because \(\lambda=(1+w)^2/(4w)\),
\[
              |\lambda|=\frac{\cosh g+\cos\theta}{2}.
\tag{1}
\]
Thus \(|\lambda|\ge1\) implies \(|\sin(\theta/2)|\le\sinh(g/2)\).
For \(0<h\le1/10\) this forces either \(g\ge h\) or \(|\theta|\le4h\):
for \(g<h\), use \(\sinh(g/2)\le g\) and
\(\sin(|\theta|/2)\ge|\theta|/\pi\). The two reciprocal roots have the
same \(g\) and the same absolute angle, even for nonreal \(\lambda\).
The slit-plane Jensen bound gives \(\sum_{\lambda}g\le C k\log(2k)\).
The number with \(g\ge h\) is therefore at most \(C k\log(2k)/h\).

## Compare the population of one short angular arc

Put \(M=N+k\). Let \(\rho\) be the angular probability measure of the
\(2N\) numerator roots in the \(w\)-coordinate, and let \(\pi_0\) be that
of the \(2M\) pivot roots \(Q_\alpha(w)=0\). All pivot roots are on the
unit circle. Pad the former list with \(2k\) copies of \(-1\) to obtain
\(\rho_*=(N\rho+k\delta_\pi)/M\). Set \(r=e^{-1/k}\) and
\(H(\theta)=\log|F(4r e^{i\theta}/(1+r e^{i\theta})^2)|\).
The holding-factor estimate bounds \(H^+\le Ck\log(2k)\);
Jensen at zero gives \(\int H\ge0\), so \(\|H\|_1\le Ck\log(2k)\)
for normalized angular measure.

For a paired root \(z\), smooth its angular atom by the circle Poisson
kernel \(P_s\) with Fourier multipliers \(e^{-|j|s}\), where
\(s=|\log(r/|z|)|\). The mean \(s\) in each list is
\(O(\log(2k)/k)\), since \(s\le1/k+g\).
With tildes denoting the resulting smoothed measures, factorization of
the lifted rational function gives the nonconstant Fourier identities
\[
  (\widetilde\rho_*-\widetilde\pi_0)^{\wedge}(j)
        =-\frac{|j|}{M}\widehat H(j).
\tag{2}
\]
Indeed each root contributes
\(-e^{-|j|s}e^{-ij\arg z}/(2|j|)\) to the coefficient of its log modulus,
including \(s=0\) by the integrable boundary logarithm. The added \(-1\)
atoms account for the exact degree difference of numerator and denominator.

Choose once and for all a smooth real bump \(0\le\eta\le1\) equal to one
on \([-4,4]\) and supported in \([-5,5]\). Periodize
\(f_h(\theta)=\eta(\theta/h)\), using the representative \([-\pi,\pi]\).
The bounds on the integral and on the integral of its third derivative give
\[
 |\widehat f_h(j)|\le C\min\{h,h^{-2}|j|^{-3}\}\ (j\ne0),\qquad
 \sum_{j\ne0}|j|\,|\widehat f_h(j)|\le C/h .
\]
Splitting the sum at \(1/h\) proves the second bound. Consequently
\(\|P_s f_h-f_h\|_\infty\le Cs/h\) by \(1-e^{-s|j|}\le s|j|\).
Equation (2) and \(|\widehat H(j)|\le\|H\|_1\) give the same order
for the smoothed pairing after division by \(M\). Undo both smoothings:
\[
 \left|\int f_h\,d(\rho_*-\pi_0)\right|
          \le C\frac{\log(2k)}{kh}.
\tag{3}
\]
Since \(f_h(\pi)=0\), positivity and \(M/N\le3\) show that the numerator
angular mass in \([-4h,4h]\) is at most a constant times the pivot mass
in \([-5h,5h]\) plus the right side of (3).

## A dimension-independent count of near-unit pivots

For a pivot angle \(\phi\) the pivot is \(\alpha=(1+\cos\phi)/2\).
Thus \(|\phi|\le5h\) requires \(1-\alpha\le25h^2/4\).
On the triangular grid \(x=i/k,\ y=j/k,\ 0\le j<i\le k\), every pivot
is at most its square-board value:
\[
     \alpha=\frac{x-y}{(1-(k/m)y)(1-k/n+(k/n)x)}
       \le \frac{x-y}{(1-y)x},\qquad
     1-\alpha\ge\frac{y(1-x)}{(1-y)x}\ge y(1-x).
\]
The relevant grid points therefore satisfy \(j(k-i)\le25k^2h^2/4\).
There are at most \(2k\) points with either factor zero. At positive
\(j\), the number of allowed positive \(k-i\) is at most \(25k^2h^2/(4j)\).
Their total is at most \(Ck^2h^2\log(2k)\). Counting angles instead of
pivots duplicates each point at most twice, with the same normalization.

Combining (1)–(3), the number of eigenvalues with \(|\lambda|\ge1\) is
at most
\[
      C\{k+k^2h^2\log(2k)+k\log(2k)/h\}.
\]
Taking \(h=k^{-1/3}\) when it is at most \(1/10\) proves the asserted
bound; increasing the absolute constant covers the finite smaller ranks
by the degree bound. This is an analytic estimate for the original
finite numerators, not a formal Lean solution of the nonvanishing claim.
