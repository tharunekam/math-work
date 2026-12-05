# A single positive signed-square price detects a superhalf limiting density

Let \(K_n\) be the convex hull of the pairs \((p,s)\) arising from square-free subgraphs of the binary \(n\)-cube, \(n\ge2\). Here \(p\) is edge density and \(s\) is the fraction of empty squares minus the fraction with just two opposite edges. Uniform facet restriction gives \(K_{n+1}\subseteq K_n\). Put \(K=\bigcap_n K_n\), \(p_*=\max_K p\) and \(L(\lambda)=\max_K(p-\lambda s)\). The alternating parity construction below gives \((1/2,0)\in K\). The exact squared-degree identity implies \(s\ge(2p-1)^2\) throughout \(K\), as shown in *signed_square_prices.md*.

**Theorem.** For any fixed finite \(\lambda>0\), \(L(\lambda)=1/2\) if and only if \(p_*=1/2\). More precisely \(\lambda(L(\lambda)-1/2)\) increases weakly to a limit in \([0,1/16]\), and that limit is positive exactly when \(p_*>1/2\).

## Replacing entire coordinate rows

Fix an individual square-free graph \(G\) and \(0\le t\le1\). Independently for each coordinate \(i\), keep its entire edge row with probability \(t\). Otherwise put in the \(i\)-edge at \(x\) exactly when \(\sum_{j\ne i}x_j\equiv b_i\pmod2\), where the phase \(b_i\) can be any fixed bit. Both endpoints give the same answer. A square using a replaced direction has **exactly one** of its edges in that direction, since the transverse flip reverses the row parity. Such a square contains neither zero edges, nor exactly two opposite edges, nor all four edges. Squares whose directions are both kept retain their old sides. Every outcome is therefore square-free.

Write \(v\) and \(o\) for the fractions of empty and opposite-edge squares, so \(s=v-o\). Each replaced row occupies exactly half its edges. Each empty or opposite-edge square survives with probability \(t^2\), and no new square of either type appears. The exact expected statistics are therefore
\[
 (p,v,o)\longmapsto\bigl(\tfrac12+t(p-\tfrac12),\ t^2v,\ t^2o\bigr).
\]
This does not require randomness in the parity phases. Uniformly retaining exactly \(k\) directions instead gives the same formula with respective multipliers \(k/n\) and \(k(k-1)/(n(n-1))\). In particular, the map \(T_t(p,s)=(1/2+t(p-1/2),t^2s)\) sends each graph point into \(K_n\). It is affine in the two input statistics, so \(T_tK_n\subseteq K_n\) and \(T_tK\subseteq K\). At \(t=0\) the pair is \((1/2,0)\) even before averaging. Every square then has two adjacent edges.

Limits of individual graphs also admit this operation directly. Changing the random choice for one entire direction changes \(p\) by at most \(1/n\). It affects only the \(2/n\) fraction of squares using that direction, and on each of them the signed score changes between its original value and zero. The change in \(s\) is at most \(2/n\). The bounded-differences inequality and a union bound show that the probability of an error exceeding \(a>0\) in either coordinate is at most
\[
 2e^{-2na^2}+2e^{-na^2/2}.
\]
For instance, taking \(a=n^{-1/3}\) realizes the transformed limit by individual graphs. This estimate is uniform in the original graph and the choice of \(t\).

## The exact coefficient at large price

Write \(\delta=p-1/2\), and set
\[
 C=\sup_{(p,s)\in K,\ \delta>0}\frac{\delta^2}{4s},
\]
with \(C=0\) for an empty index set. A point with \(\delta>0\) has \(s\ge4\delta^2>0\), so \(C\le1/16\). Given \(0<\lambda_1\le\lambda_2\), apply \(T_{\lambda_1/\lambda_2}\) to a maximizer at \(\lambda_1\). This gives
\[
 \lambda_2(L(\lambda_2)-1/2)\ge\lambda_1(L(\lambda_1)-1/2).
\]
For \(\delta>0\), completing the square gives \(\lambda(\delta-\lambda s)\le\delta^2/(4s)\). A point with \(\delta\le0\) contributes at most zero. Conversely for any fixed feasible \(\delta>0\), take \(t=\delta/(2\lambda s)\) once \(\lambda\ge\delta/(2s)\). Its transformed point gives exactly \(\lambda(t\delta-\lambda t^2s)=\delta^2/(4s)\). Therefore
\[
 \lim_{\lambda\to\infty}\lambda(L(\lambda)-1/2)=C.
\]
For *every* fixed positive price, an original point with \(\delta>0\) can be contracted by any sufficiently small positive \(t\) so that \(t\delta>\lambda t^2s\). This proves the single-price criterion. Conversely when \(p_*=1/2\) every feasible point has \(p\le1/2\), \(s\ge0\), and \((1/2,0)\) attains the maximum for every price. In particular an estimate \(L(\lambda)-1/2=o(1/\lambda)\) along just one unbounded price sequence would suffice to prove the Erdős conjecture.

The same single-price test works with the nonnegative empty-square fraction alone. Define \(V(\lambda)=\max(p-\lambda v)\) on the limiting feasible set of \((p,v)\), obtained by the same nested-facet construction. Its maximum density is also \(p_*\). A superhalf point contracts to one with \(t\delta-\lambda t^2v>0\) for sufficiently small \(t>0\). Conversely, if \(p_*=1/2\), \(v\ge0\) and the parity construction attains \(V(\lambda)=1/2\). Thus one dimension-uniform asymptotic inequality \(p\le1/2+\lambda v\) for a finite positive constant \(\lambda\) would settle the conjecture.

## Curvature of the lower boundary

Suppose \(\delta_*=p_*-1/2>0\). For \(0\le u\le\delta_*\), let \(f(u)\) be the minimum \(s\) at density \(1/2+u\). Compactness and the contraction guarantee a nonempty compact section. Applying \(T_t\) gives \(f(tu)\le t^2 f(u)\), so \(f(u)/u^2\) is nondecreasing on \((0,\delta_*]\). It is bounded below by four and above by \(f(\delta_*)/\delta_*^2\). Consequently
\[
 \kappa=\lim_{u\downarrow0}\frac{f(u)}{u^2}\ \text{ is finite},\qquad
 4\le\kappa,\qquad C=\frac1{4\kappa}.
\]
For any maximizer \((1/2+u_\lambda,s_\lambda)\) at finite positive price, the single-price criterion gives \(u_\lambda>0\). Since \(s_\lambda\ge\kappa u_\lambda^2\),
\[
 \kappa\left(\lambda u_\lambda-\frac1{2\kappa}\right)^2
 \le \frac1{4\kappa}-\lambda(L(\lambda)-1/2)\longrightarrow0.
\]
Thus \(\lambda u_\lambda\to1/(2\kappa)\) and \(\lambda^2s_\lambda\to1/(4\kappa)\), uniformly over choices of optimizer. The second limit follows by subtracting \(\lambda(L(\lambda)-1/2)\) from \(\lambda u_\lambda\).

In particular, suppose every limiting graph pair with surplus \(0<u\le u_0\) satisfies \(s\ge g(u)\), where \(g(u)/u^2\to\infty\) as \(u\downarrow0\). Then \(p_*=1/2\). Indeed the contractions of any individual superhalf limiting pair would have exactly constant \(s/u^2\) down to arbitrarily small positive surplus. Every point of the nested feasible set can be realized by individual graphs as in *signed_square_prices.md*. This criterion applies equally to a bound proved directly for all cofinal graph sequences. The elementary squared-degree bound has a finite coefficient of four and leaves open whether any superhalf limiting pair exists.

The finite replay in *signed_row_contraction.py* enumerates every square-free input in dimensions two and three, every row assignment, and the exact mean statistics at \(t=0,1/3,2/3,1\). The output is in *signed_row_contraction.txt*.
