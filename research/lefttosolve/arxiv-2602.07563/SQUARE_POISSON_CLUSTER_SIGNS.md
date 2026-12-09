# Strict alternation of the logarithmic Taylor coefficients of the square pole profile

For the limiting function \(S(t)\) of [the square Poisson profile](SQUARE_SPACINGS_POISSON_PROFILE.md), \(t=k^2(1-u)\), one has
\[
                    (-1)^{n-1}[t^n]\log S(t)>0\qquad(n\ge1).                  \tag{1}
\]
This is a statement about the complete Taylor germ. It gives neither a complete Bernstein representation nor unrestricted right-half-plane nonvanishing.

Write \(B=B_1(t)\). At real positive \(t\), its \(p\)-th moment is an integral over \(x_1,\ldots,x_p\ge0\). The Poisson exponential formula gives the factor
\[
 e^{-\sum_i x_i/t}\exp\left[\int_0^\infty
       \left(e^{-\sum_i(x_i-y)_+/t}-1\right)dy\right].
\]
Indeed any Poisson point at \(y\) contributes \(e^{-\sum_i(x_i-y)_+/t}\), independently across the process. With \(r_i=e^{-x_i/t}\), \(v=e^{-y/t}\), define
\[
 H_p(r)=\int_0^1[1-\prod_i \min(1,r_i/v)]\,dv/v .
\]
Termwise expansion of \(e^B\) now gives the exact equal-activity integral
\[
       S(t)=\sum_{p\ge0}\frac{t^p}{p!}\int_{[0,1]^p} e^{-tH_p(r)}\,dr.
\]
Here \(0\le H_p(r)\le\sum_i[-\log r_i]\) by the union bound inside the integral. Consequently the series converges normally and is analytic on \(|t|<1\). This identifies it with the Taylor germ continued from the positive real axis.

For \(0<c<1\) truncate the \(v\)-integral to \([c,1]\), obtaining \(H_{p,c}\) and \(S_c\). Compact domination proves \(S_c\to S\) locally uniformly in \(|t|<1\). In the finite-measure truncated problem the Poisson exponential formula backwards gives
\[
 e^{t\log(1/c)} S_c(t)
 = \sum_{p,q\ge0}\frac{t^{p+q}}{p!q!}
    \int_{[0,1]^p}\int_{[c,1]^q}
        \prod_{i,j}(1-g_{ij})\,dr\,\prod_j dv_j/v_j,
       \qquad g_{ij}=1-\min(1,r_i/v_j)\in[0,1].
\]
This is a two-type gas with repulsion only between opposite types. By expanding its finite products and grouping components using the labelled exponential formula, coefficients of its formal logarithm sum precisely over connected spanning graphs on each labelled set, with edge weights \(-g_{ij}\).

For each fixed configuration on \(n=p+q\ge2\) sites, form a random bipartite graph by independently retaining each opposite-type edge with probability \(g_{ij}\). Its expectation of the signed sum of connected spanning subgraphs is exactly that connected coefficient integrand. For every deterministic graph the signed sum multiplied by \((-1)^{n-1}\) is nonnegative. One elementary proof groups spanning edge subsets by whether a fixed edge is used: the resulting signed connected sum obeys deletion minus contraction. After multiplying by the alternating sign this is deletion plus contraction. Disconnected graphs contribute zero, the single isolated vertex contributes one, and a loop makes the signed sum vanish by cancellation. This proves nonnegativity by induction, also for parallel edges arising under contraction.

All connected integrands therefore share the sign in (1). Strictness for \(n\ge2\) follows from the type pattern \(p=1,\ q=n-1\), which gives a star with all its edges compulsory. For example integrate \(0<r_1<1/4,\ 1/2<v_j<1\); this supplies a fixed strictly positive lower bound for each \(n\), uniformly in \(c<1/2\). The linear term is one after subtracting the free second-type singleton \(t\log(1/c)\). Finally the local convergence at \(S_c(0)=S(0)=1\) transfers each logarithmic coefficient and its strict lower bound. This proves (1).
