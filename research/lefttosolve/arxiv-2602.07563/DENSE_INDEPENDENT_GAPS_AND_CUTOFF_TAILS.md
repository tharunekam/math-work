# Exact independent gaps and a bound for complex cutoff tails

Use the balanced notation \(m=n=2k,\ v=2u\), with finite cube partition \(\mathcal Z_k(v,T)=v^kZ_{k,v}(T)\) and physical transform \(F_k(u)=\mathbb E[\exp(4kuC)]\), where \(C\) is the minimum size-\(k\) matching cost on the \(2k\times 2k\) board of unit-rate exponential entries. In particular \(F_k(0)=1\). For each integer \(1\le s\le k\) set
\[
 X_s=(1+s/k)/2,\quad R_s=k+s(1-X_s).
\]
Let \(\Delta_s\) be independent exponentials of rates \(R_s\), traversed in the order \(k,k-1,\ldots,1\). On the consecutive segments of lengths \(\Delta_s\) define \(X(t)=X_s\), let \(U_i=\sum_{s=k-i+1}^k\Delta_s\), and solve
\[
         J'=X-(X-v)J,\qquad J(0)=1 .
\]
The exact normalized physical transform satisfies
\[
                       F_k(v/2)=\mathbb E\prod_{i=1}^k J(U_i).           \tag{1}
\]
In particular this is a cutoff-free representation with independent positive gaps. For real \(v\le0\), every factor in (1) is positive.

To prove it, first take real \(v>0\) close to zero in the original cube integral. At ordered \(U_i\), each integrated \(V_i\) contributes
\[
 e^{-vU_i+\int_0^{U_i}X}\left[1+v\int_0^{U_i}
           \exp\left(-\int_r^{U_i}(X-v)\right)dr\right]
\]
after including its overshoot normalization \(v\). The bracket equals \(J(U_i)\), by variation of constants. The one-site exterior term \((v-1)\sum U_i\) cancels the \(v\)-dependent exterior. The ordered cube integral is therefore \(k!\) times the integral of
\[
 \exp\left[-\sum_{s=1}^k s(1-X_s)\Delta_s\right]\prod_iJ(U_i)
 \quad \text{over }\Delta_s\ge0,\ \sum_s\Delta_s\le T .
\]
Integrating \(k e^{-kT}\) gives precisely the independent rates \(R_s\). At \(v=0\), \(J\equiv1\), and dividing by this value gives (1). The fixed-cutoff identity is entire after scaling the ordered simplex, so it continues to all \(v,T\). For \(\Re v\le0\) and positive real gaps, the physical integral in (1) converges absolutely by the bound below. Equality follows by analytic continuation through an overlapping neighborhood of zero and throughout the left half plane.

Indeed
\[
 J(t)=e^{vt-\int_0^t X}
         +\int_0^t X(r)e^{v(t-r)-\int_r^t X}\,dr .                      \tag{2}
\]
The coefficients of the exponentials in \(v\) form a positive probability distribution of ages, giving \(|J(t)|\le1\) for \(\Re v\le0\). The joint complex cutoff satisfies a useful extension. Take \(T=t+i\sigma,\ t>0,\ c=T/t\). Let \(\theta=\arg T\) and \(\tilde v=\Re(vc)\). After radial scaling of the ordered simplex, (2) gives
\[
 |J(c h;v)|\le |c|J(h;\tilde v)\quad(0\le h\le t),
 \qquad
 |e^{-kT}\mathcal Z_k(v,T)|\le
 (\sec\theta)^{2k}e^{-kt}\mathcal Z_k(\tilde v,t).                      \tag{3}
\]
Here the reference \(h\)-path has the same ordering and stage values. In (2) the atom costs no \(|c|\), and the integral costs \(|c|\) from its differential. The other \(|c|^k\) is the ordered \(U\) Jacobian. The exterior real part is exact. If \(v\) is in the upper left quadrant and \(T\) in the upper right, then \(\tilde v\le0\), so the rightmost partition is at most \(\mathcal Z_k(0,t)\). Conjugation gives the opposite signs of imaginary parts simultaneously.

Under the physical \(v=0\) cutoff law \(T\) is the sum of the independent gaps in (1) and an independent exponential of rate \(k\). In particular with its density denoted \(p_{0,k}\), for real \(\delta>-1\)
\[
 \frac1k\log p_{0,k}(t)
 \le \delta t-\frac1k\sum_{s=1}^k\log(1+\delta k/R_s)+\frac{\log k}{k}.
\]
To see this tilt all \(k+1\) exponentials by \(e^{-k\delta T}\). The tilted density is bounded above by the supremum \(k(1+\delta)\) of its last exponential density, and that last factor cancels the corresponding normalizer. This bound and (3) give explicit estimates on real tails and vertical contour segments.

These formulas do not prove the full physical left disk. At present the tail estimates have not been shown to overlap a certified contour region on which the conditional saddle controls the integrand.
