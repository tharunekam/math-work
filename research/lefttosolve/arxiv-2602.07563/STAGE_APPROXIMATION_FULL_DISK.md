# A surplus-uniform sub-three-halves long dimension for the full zero-free disk

There is an absolute \(C\) such that, for all integer dimensions
\[
              m\ge n\ge k\ge2,\qquad m\ge C k^{149/100}\log(2k),             \tag{1}
\]
the literal iid exponential matching transform is nonzero everywhere in \(|u|<1\), \(u=kz/(mn)\). The bound also applies after transposing the board. The other full-disk results give stronger scales in some dimension regimes. Here the exponent saving and constant are uniform down to \(n=k\).

We use the physical row, finite-logarithm identities, transfer kernel estimates and labelled partition criterion established in [the four-thirds proof](FOUR_THIRDS_FULL_DISK.md). The argument below supplies a different estimate in the simultaneous closing-pole and closing-surplus regime. All \(O(\cdot)\) constants are absolute. Increase the constant in (1) so \(\theta=k/m\le1/30\). We may prove asymptotic estimates for \(k\) sufficiently large; the estimates \(A=O(\log(2k))\), \(B=O(\sqrt{k})\) in the cited finite hierarchy cover all remaining \(k\) after increasing \(C\).

## The exact finite hierarchy

Write \(b=n-k\), \(\beta=b/n\), \(v=(n/k)u\), \(\Lambda=\log(2k)\), and
\[
 a_j=\frac{nj}{k(b+j)},\quad x_j=1-a_ju,\quad
 \gamma_j=\frac{a_j u/j-1/m}{x_j},\quad \eta_j=\frac{1}{m x_j}.
\]
The finite log \(L_j(t)\) through order \(j\) is the formal log of
\(\sum_{d=0}^j m^d q_{j,d} t^d/d!\), where \(q_{j,d}\) is the true no-death normalized endpoint row divided by \(\binom jd\). Write \(D_t=t\partial_t\), \(X_j=\gamma_j D_tL_j-m\eta_j t\), \(Y_j=-D_tL_{j-1}/j\) and \(N(x)=x-\log(1+x)\). Through order \(j\) the physical row gives
\[
 (1+d\gamma_j)L_{j,d}=(1-d/j)L_{j-1,d}+m\eta_j{\bf1}_{d=1}
                      +[t^d](N(X_j)-N(Y_j)).                                 \tag{2}
\]
The missing old degree \(j\) cancels in the linear part, and the nonlinear forcing only uses lower degrees. Use the following consequences from the cited proof and its degree-one input:
* \(|X_{j,1}|+|L_{j,1}|/j=O(\Lambda)\).
* If \(S_{j,d}=\sum_{i=d}^j |1+d\gamma_i|^{-1}
   \prod_{\ell=i+1}^j|(1-d/\ell)/(1+d\gamma_\ell)|\), then
\[
 d S_{j,d}/j\le9,\qquad d|\gamma_j| S_{j,d}\le C\sqrt{j/d}\quad (2\le d\le j). \tag{3}
\]
The local \(j\) in the latter is precisely the Cauchy--Schwarz bound on \(S_{j,d}/|G_{j,d}|\) just before (7) in the cited proof, together with its separate \(j\le2d\) bound. Its proof and the degree-one bound include \(b=0\). Thus all actual coefficients \(|L_{j,d}|\), \(|\Delta L_{j,d}|\) for \(d<j\), \(|X_{j,d}|\) and \(|Y_{j,d}|\) for \(d<j\) are at most \(k(C k)^d\). Here \(\Delta f_j=f_j-f_{j-1}\). This coarse estimate follows by the same scalar majorant as in (2), with \(B=C\sqrt{k}\).

When \(\beta\ge k^{-7/16}\), the four-thirds theorem already proves (1): its power of \(k\) is at most \(4/3+7/48=71/48<149/100\). When \(|1-u|\ge k^{-49/100}\), one has \(|x_j|\ge |1-u|/4\), by splitting on \(a_j\ge1/2\) and writing \(x_j=(1-a_j)+a_j(1-u)\). Thus \(j|\gamma_j|=O(k^{49/100})\); the first bound in (3) gives \(d|\gamma_j|S_{j,d}=O(k^{49/100})\). The same scalar majorant and terminal deletion criterion as in the cited proof give (1) here. It remains to work uniformly in the corner
\[
                b\le 2k^{9/16},\qquad |1-u|\le k^{-49/100}.                    \tag{4}
\]

## An alternative form with regular stage differences

The row before taking logarithms reads
\((1+X_j)e^{L_j}=(1+Y_j)e^{L_{j-1}}\) through order \(j\). In what follows we use this identity only at rows \(j\) strictly larger than every degree under consideration, so the old finite log is defined through the required order. Put
\[
 \begin{split}
 g_j&=\frac{j x_j}{1-j/m}
     =\frac{j}{b+j}\frac{b+(1-v)j}{1-j/m},\qquad
 G_{j,d}=\frac{(1-d/j)g_j}{d},\\
 P_j&=-Y_j\,\Delta L_j+(1+Y_j)
                  \big(e^{-\Delta L_j}-1+\Delta L_j\big).
 \end{split}
\]
Since \(X_j-Y_j=\gamma_j D_tL_j+D_tL_{j-1}/j-m\eta_j t\), expansion of \((1+Y_j)(e^{-\Delta L_j}-1)\) gives
\[
 (1+G_{j,d}\Delta)L_{j,d}=B_{j,d},\qquad
 B_{j,d}=\frac{j}{1-j/m}{\bf1}_{d=1}+\frac{g_j}{d}[t^d]P_j.                  \tag{5}
\]
Here \([t^d]P_j\) involves only \(\Delta L_{j,\ell},Y_{j,\ell}\) for \(\ell<d\). For positive integer \(j\) in the physical range, \(\Re G_{j,d}\ge0\), and the homogeneous multiplier in (5) is exactly \(A_{j,d}=G_{j,d}/(1+G_{j,d})\), of modulus at most one. In particular no division by a small \(x_j\) occurs in (5).

## Smooth approximate solutions up to a growing degree

Take
\[
 J=\lfloor k^{7/8}\rfloor,\qquad D=\lfloor k^{1/50}\rfloor,\qquad
 N=\lfloor k^{1/16}\rfloor .
\]
Integers large enough that \(2J+2<k,\ D<J/2,\ N,D\ge2\) suffice. Continue \(g,G,B_{\cdot,1}\) as rational functions in the stage \(z\), on the complex \(J/4\) neighborhood of the real segment \([J,k]\). Here \(|z|\asymp |b+z|\) and \(|1-z/m|\ge1/2\). By (4),
\[
 |g(z)|+d|G(z,d)|\le C k^{9/16},\qquad |B_{z,1}|\le Ck.                      \tag{6}
\]
The degree-one equality in (5) gives \(B_{z,1}=z/(1-z/m)\).

Use nested domains \(\Omega_i\) of distance less than \(J/4-iw\) from \([J,k]\), with \(w=J/[16D(N+5)]\), for \(0\le i\le D(N+5)+2\). All contain the \(J/8\) neighborhood of \([J,k]\), and \(w\to\infty\). A Cauchy disk of radius \(w/2\) along the unit segment from \(z-1\) to \(z\) gives
\[
 \|\Delta f\|_{\Omega_{i+1}}\le(2/w)\|f\|_{\Omega_i};
 \qquad \|f(\cdot-1)\|_{\Omega_{i+1}}\le\|f\|_{\Omega_i}.
\]
Consequently each application of \(-G(\cdot,d)\Delta\) on one smaller domain has norm at most
\[
             q=C k^{9/16}/w\le k^{-1/5}.                                      \tag{7}
\]
Indeed \(9/16-7/8+1/50+1/16=-23/100\). Also \(k/w=O(k^{83/400})=O(k^{21/100})\).

Construct \(\widetilde L_d(z)\) successively for \(d=1,\ldots,D\). Form \(\widetilde B_d\) from (5) using the previously constructed degrees, with \(\widetilde Y_\ell(z)=-\ell\widetilde L_\ell(z-1)/z\) and \(\Delta\widetilde L_\ell(z)=\widetilde L_\ell(z)-\widetilde L_\ell(z-1)\). Then set
\[
       \widetilde L_d=\sum_{p=0}^{N-1}(-G(\cdot,d)\Delta)^p\,\widetilde B_d.     \tag{8}
\]
For precise domain bookkeeping, if degree \(d-1\) ended on \(\Omega_{(d-1)(N+5)}\) with bounds for \(\widetilde L,\widetilde Y,\Delta\widetilde L\), then \(\widetilde P_d,\widetilde B_d\) are bounded on that same domain. Use \(N\) further strips for the sum and its residual and one more each for differences and shifts. This uses at most \(N+5\) strips per degree. The first degree starts on \(\Omega_0\).

On the corresponding domains, (7) gives \(\|\widetilde L_d\|\le 2\|\widetilde B_d\|\) and
\[
 \|(1+G\Delta)\widetilde L_d-\widetilde B_d\|\le q^N\|\widetilde B_d\|.         \tag{9}
\]
At degree one, \(\|\widetilde Y_1\|+\|\Delta\widetilde L_1\|+\|\widetilde L_1/z\|\le C k^{21/100}\). At \(d\ge2\), each of \(\|\widetilde Y_d\|\), \(\|\Delta\widetilde L_d\|\), \(d\|\widetilde L_d/z\|\) is at most \(C\|\widetilde P_d\|\) since \(k^{9/16}/w=o(1)\) and \(k^{9/16}/J=o(1)\). The power series defining \(P\) is bounded coefficientwise, if \(|Y|,|\Delta L|\) are majorized by \(H\), by
\(H^2+(1+H)(e^H-1-H)\le_{\rm coeff}4H^2/(1-H)^2\).
An elementary nonnegative scalar majorant \(H=C k^{21/100}t+C' H^2/(1-H)^2\) stays bounded at \(t=c k^{-21/100}\) by iteration from zero with a sufficiently small absolute \(c\). Thus for all the constructed degrees, all three displayed coefficient norms and \(\|\widetilde P_d\|\) are at most \((Ck^{21/100})^d\). The same bound applies to the coefficients of \((1+\widetilde Y)e^{-\Delta\widetilde L}-1\), after increasing \(C\). In particular (9) is at most \(\exp(-k^{3/50})\) uniformly for \(d\le D\): \(q^N\le\exp[-(N/5)\log k]\), while \(\|\widetilde B_d\|\le k(Ck)^d\) and \(D=o(N)\). All domains used still include real integer rows \(J,\ldots,k\) and their immediate predecessors.

## Comparison with the physical solution

On \(J\le j\le2J+1\), \(1\le d\le D\), the decomposition \(G_{j,d}=p_j+t_j(1-u)\) has
\[
 c b/d\le p_j=\frac{(j-d)b(k-j)}{d k(b+j)(1-j/m)}
                  \le C b/d,\qquad 0\le t_j\le C J/d.
\]
The lower bound uses \(j\gg b+D\) and \(2J=o(k)\). It also holds at \(b=0\). Therefore
\[
 -\log|A_{j,d}|\ge c\,\frac{d(b+d)}{(b+d+J|1-u|)^2}.                         \tag{10}
\]
For example square \(|A|^{-1}\), use \(\Re G\ge p_j\), \(|G|\le C(b+J|1-u|)/d\), and \(\log(1+t)\ge t/(1+t)\); if \(G=0\) the product vanishes. Over any \(I=\lfloor J/D\rfloor\) consecutive rows in this range, (10) yields
\[
                         \prod |A_{j,d}|\le \exp(-c k^{17/200}).              \tag{11}
\]
Indeed when \(b\) dominates the denominator's three summands the sum of the exponents is at least \(cJ/(Db)\), when \(d\) dominates it is at least \(cJ/D\), and when \(J|1-u|\) dominates it is at least \(c/(D J|1-u|^2)\). The respective powers of \(k\) in (4) are at least \(7/8-1/50-9/16\), \(7/8-1/50\), and \(98/100-1/50-7/8=17/200\).

Let \(e_{j,d}=L_{j,d}-\widetilde L_d(j)\). We prove that \(|e_{j,d}|\) is exponentially small for all \(j\ge J+dI\), \(d\le D\). Both actual and smooth coefficients of order \(\ell\le D\) in \(\Delta L,Y\) are bounded by \((C k^2)^\ell\) on these rows by (3) and (6)--(9). Whenever \(|e_{j,\ell}|,|e_{j-1,\ell}|\le E\) for every \(\ell<d\), the two degree-\(d\) coefficients of \(P\) consequently differ by at most \(\exp(C D\log k) E\). To see this, expand the products in its defining exponential: each ordered composition of total degree \(d\) contributes at most \(2d E (Ck^2)^d\) by the telescoping product identity; the number of compositions and the extra \(Y\) choice cost at most \(C^d\). The factorials in the exponential are at most one after reciprocation. Multiplication by \(g_j/d\) costs at most another \(Ck\).

Subtracting (5) and (9) now gives a scalar equation with multiplier \(A_{j,d}\), forcing error bounded by \(\exp(CD\log k)E+\exp(-k^{3/50})\), and initial error bounded by \(\exp(CD\log k)\) at row \(J+(d-1)I\). The inverse divisor \(1/(1+G)\) has modulus at most one. At \(d=1\) the nonlinear forcing is zero. Induct on \(d\). For every \(j\ge J+dI\) the initial error is multiplied by at most (11), since its first \(I\) rows lie in \([J,2J+1]\) and all later \(|A|\le1\). There are at most \(k\) inhomogeneous terms. Thus, with \(E_d\) the maximum error at all degrees \(\ell\le d\) on their respective intervals \(j\ge J+\ell I\), \(E_0=0\), we have
\[
 E_d\le e^{C D\log k} E_{d-1}
       + k e^{-k^{3/50}}+\exp(CD\log k-c k^{17/200}).
\]
Constants absorb all polynomial factors multiplying \(E_{d-1}\). Since \(D^2\log k=o(k^{3/50})\), it follows that \(E_D\le\exp(-k^{1/20})\) for large enough \(k\). This comparison uses only the actual triangular rows and never evaluates the physical solution at a noninteger stage.

For \(j\ge2J+1\) both \(j\) and \(j-1\) lie beyond all the applicable comparison thresholds. Using \(X_j=(1+Y_j)e^{-\Delta L_j}-1\) and the same telescoping estimate gives
\[
     |X_{j,d}|+d|L_{j,d}|/j\le (Ck^{21/100})^d \qquad (1\le d\le D).           \tag{12}
\]
The physical degree-one coefficient bound \(O(\Lambda)\) still applies separately. The stage approximation therefore controls all the low degrees through the crossover, including arbitrarily close to the first pole.

## All degrees and the unconditioned terminal row

For \(j\le2J+1\), (3) and the majorant from the four-thirds proof give
\[
 |X_{j,d}|,\ d|L_{j,d}|/j
       \le 2A(8AB)^{d-1},\qquad A=C\Lambda,\quad B=C\sqrt{2J+1},               \tag{13}
\]
with enlarged absolute constants. Indeed that majorant is bounded by \(1/(4B)\) at \(1/(8AB)\). This estimate applies at every degree in these rows. Combining (12) and (13) yields, uniformly for degrees \(1\le d\le D\) and all applicable rows,
\[
 |X_{j,d}|,\ d|L_{j,d}|/j\le A_0 K^{d-1},\qquad A_0=C\Lambda,\quad K=C k^{9/20}.
\]
For (12) at \(d\ge2\) use \(21d/100\le(42/100)(d-1)<(9/20)(d-1)\). The early row exponent is \(7/16<9/20\), so it absorbs the logarithm in (13). The same bounds pass to \(Y_{j,d}\) when \(d<j\).

At degrees \(d>D\), (3) bounds both pieces of the response to the degree-\(d\) forcing in (2) by \(C M\), \(M=k^{49/100}\). The old \(Y\) in its nonlinear term only needs lower degrees. Consequently one nonnegative majorant for \(|X_{j,d}|\) and \(d|L_{j,d}|/j\) at every \(d\le j\) is the coefficient of
\[
                H=\frac{A_0 t}{1-Kt}+ C M\,\frac{H^2}{1-H}.
\]
Taking \(t_0=c/(K+A_0 M)\) with a sufficiently small absolute \(c\), iteration from zero stays below \(1/(4CM)\) after enlarging \(C\) if necessary. It follows that \(d|L_{k,d}|\le k[C' k^{49/100}\log(2k)]^d\).

Finally, on the \(k\) labelled positions the exact normalized terminal sum is the partition function for disjoint sets with activity \(d!L_{k,d}/m^d\) on each \(d\)-set. The same explicit deletion bound as in the four-thirds proof gives nonvanishing when \(m\ge C k^{149/100}\Lambda\); the physical no-death factor has no zero on \(|u|<1\). This proves (1).
