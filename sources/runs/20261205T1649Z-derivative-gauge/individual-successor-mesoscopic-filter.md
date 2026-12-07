# Uniform laws for an individual specified successor prime

Let \(Y=\sum_q B_q w(q)\), \(w(q)=\log(q/(q-1))\). At a fixed \(y>0\) suppose its CDF has finite positive ordinary derivative \(L_y\). Let \(Y_{<p}\) be the prefix at primes strictly below \(p\). Fix an interval \(I\) of finite positive length. Uniformly for individual primes \(H^{v_0}\le p\le H^{v_1}\) with fixed \(0<b<v_0\le v_1<1\), set
\[
 W_p=\{Y_{<p}+w(p)\in y+I/H\},\qquad
 A=[a,b],\quad 0<a<b,\ b/a\le1.05 .
\]
For each fixed \(k\ge K(a,b)\) from polynomial-mesoscopic-occupancy.md,
\[
 H\Pr(W_p,N_A=k)\ \longrightarrow\
 L_y |I|\,\Pr\{\operatorname{Pois}(\log(b/a))=k\}.                         \tag{1}
\]
The convergence is uniform in the particular prescribed new prime. If the full prefix through \(H\) is used, the event that this prime is the largest selected one has the exact extra factor \(p^{-1}V(H)/V(p)\), with \(V(t)=\prod_{q\le t}(1-1/q)\). For \(v_1<1/2\) the prime-parent offset \(p-Q_n\) has subunit size \(\asymp p^2/H\) on fixed signed positive Euler-ratio dyads. Thus (1) supplies the usual prime odds for each successor on its indicated lower-prime sector even at that fine resolution.

## Transfer from the full law to the moving predecessor prefix

For \(Q\to\infty,\ Q\le C p\), the rescaled prefix measures \(Q\,\operatorname{Law}(Q(Y_{<p}-y+s_p))\) converge against compactly supported uniformly bounded Lipschitz tests to \(L_y\) times Lebesgue measure, uniformly in \(|s_p|\le C'/p\). The corresponding assertion for the full law follows from differentiability and uniform convergence of cumulative increments on compacts, since \(Q s_p=O(1)\).

To compare the laws write \(Y=Y_{<p}+T_p\). Their independence and \(\mathbb E T_p\ll1/(p\log p)\) give a uniform bound \(\Pr(|Y_{<p}-y|\le t)\ll_y t\) for \(t\ge1/Q\): with probability tending to one \(T_p\le t\), and the full variable then belongs to the enlarged radius \(2t\) interval. For radii bounded below one may use the trivial upper bound. For a Lipschitz test, on \(T_p\le\epsilon/Q\) the change in its value is \(O(\epsilon)\), and it can be nonzero only in a prefix interval with mass \(O(1/Q)\). On \(T_p>\epsilon/Q\), condition on \(T_p=t\): the two test supports have total prefix mass \(O(t+1/Q)\) by the same local upper bound at \(y\). After multiplication by \(Q\) this last error is \(O_\epsilon(Q/(p\log p))=o(1)\). Sending \(\epsilon\) to zero proves the transfer.

Now apply the fixed factorial moment argument of high-factorial-all-cutoff-tangents.md to the prefix \(Y_{<p}\), deterministic shift \(s_p=w(p)\), and the marked band \(A\). In every term the lowest dyadic prime scale \(Q\) is at most \(p\), tends to infinity uniformly and the preceding transfer supplies exactly the needed Lipschitz test limit for the residual ordinary prefix. Prime odds in the fixed band are unchanged since \(H^b<p\). The same collision estimates and factorial size bias prove (1). This proof allows every fixed higher count constraint in bands strictly below the prescribed prime and separated from \(A\), using the bounded shifts in the original high-factorial proof.

## Filtering the weighted exceptional children

There is a quantitative upper estimate for a different lower-prime condition. Use Euler-ratio coordinates at \(x=e^{-y}\). For a positive child \(m=np\), with all primes of squarefree \(n\) below \(p\), write \(T_m=1/(\varphi(m)/m-x)\) and
\[
 U_m=\frac{(\log m/\log T_m+1/4)T_m}{m(\log T_m)^2}.
\]
For a dyad \(H<T_m\le2H,\ P\le p<2P,\ 4\le P\le H\), put \(L=\log H,\ \ell=\log L,\ u=\log(2P)/L\) and \(Z(n)=\sum_{q\mid n}(\log q/L)^3\). There are absolute \(M_0,c>0\) such that for every \(M\ge M_0\) and all sufficiently large \(H\),
\[
 \sum_{\substack{H<T_{np}\le2H,\ P\le p<2P,\ p=P^+(np)\\Z(n)>M}}
 U_{np}
 \ll_x \frac{(L/\ell)^{2/3}}{L^2}e^{-cM/u^3}
                  +\frac{H^{-1+o(1)}}{L^2}.                                \tag{2}
\]
Here no assumption on the distribution of primes in the individual final short interval around \(Q_n\) is made.

First consider the ordinary prefix before each specified \(p\). The child Euler-ratio event on the left is contained in \(Y_{<p}+w(p)\in y+[-C_x,C_x]/H\). Apply the uniform growing-tuple argument of uniform-conditioned-cubic-height.md with upper endpoint \(\log p/L\), and with that moving center. The upper proof only uses the residual upper mass in a radius \(O((1+m')/Q)\) interval, where \(m'\le2L/\ell\) is the number of inserted marks and \(Q\le Cp\) is their smallest dyad. The prefix upper bound at \(y\) just proved applies, because the shift \(w(p)=O(1/p)\) also lies within that radius. Complete dyads may extend above \(p\) in the unrestricted insertion majorant, while the residual remains the ordinary prefix before \(p\). If \(p\) is below the moving cutoff \(D(\ell/L)^{1/3}\) in exponent coordinates, the entire cubic sum on the count-truncated event is bounded by a fixed constant. Otherwise the same geometric partition can be anchored at the moving top \(\log p/L\). All constants in the certificate and its Poisson union bound are uniform in that endpoint. The small-end contribution on the count truncation is uniformly bounded. The result, for all \(t\ge M_0\), is
\[
 H\Pr\{W'_p,\ Z(n)>t,\ N_{<p}\le 2L/\ell\}
                 \ll_x e^{-c t/u^3},
\]
where \(W'_p\) denotes the enlarged signed child window. The ordinary count tail beyond \(2L/\ell\), even with any fixed polynomial count weight, costs \(H^{-2+o(1)}\) uniformly in \(p\). The predecessor height satisfies \(\log n/L\le N_{<p}^{2/3}Z(n)^{1/3}\). Integrating the exponential tail from \(M\) up, slightly decreasing \(c\) to absorb the factor \(1+M^{1/3}\), bounds
\[
 H\,\mathbb E_{<p}[(1+\log n/L)1_{W'_p,\; Z(n)>M}]
 \ll_x (L/\ell)^{2/3}e^{-cM/u^3}+H^{-1+o(1)} .
\]
For bounded small \(p\) the high-cubic event on the count truncation is empty and no asymptotic prefix comparison is required.

In the exact ordinary prefix through \(2H\) the largest-prime condition at \(p\) costs \(p^{-1}V(2H)/V(p)\ll (\log(2P))/(p L)\). The fixed dyad has \(\sum_{P\le p<2P}1/p\ll1/\log(2P)\). Finally its actual label probability \(V(2H)/\varphi(m)\) satisfies
\(U_m\ll_x (H/L)(1+\log n/L)V(2H)/\varphi(m)\) on the indicated child dyad. These three bounds give (2). Over disjoint geometric dyads \(H=2^j,\ P=2^i\le H\), the subfamily with
\[
                Z(n)> M_0+C u^3\log\log H
\]
has finite total child potential if the absolute \(C\) is sufficiently large. Indeed there are \(O(L)\) prime dyads at a fixed \(H\) and the exponential in (2) then saves an arbitrarily large fixed inverse power of \(L\). The low-cubic parents outside this filter are still eligible for the divergent short-successor excess required by the derivative hypothesis.
