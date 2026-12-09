# The exact balanced conditional partition in a complex sector

Let \(m=n>k,\ \tau=k/n,\ \beta=1-\tau,\ t=k(1-u)/(\beta-1+u)\). Assume \(0<\tau\le\tau_*\) and \(|t|/k\le c_*\), with sufficiently small absolute positive constants. Use the [balanced Mellin identity](BALANCED_FIRST_POLE_MELLIN_LIMIT.md) with
\[
 q=\beta/(1+\tau t/k),\qquad d=1-q=\tau(1+t/k)/(1+\tau t/k),\qquad
 \alpha=\tau^2(1+t/k)/\beta .
\]
In particular \(|q|\le1-c\tau,\ |d-\tau|\le C\tau |t|/k\) and \(|\alpha|\le C\tau^2\). Write \(y=\log(1/x)\), and let \(G(y)=(1-e^{-y})^{k-1}W_k(e^{-y},t)\) denote its complete conditional integrand. Then \(G\) continues holomorphically to \(|\arg y|<\pi/3\), and throughout the part with \(\Re y\ge Y_0\), for an absolute \(Y_0\), there is an analytic \(D(y)\) with
\[
 \begin{split}
 G(y)&=\exp[-k e^{-y}D(y)],\\
 D(y)&=(1-1/k)(1+dy)+d/k+\mathcal E(y),\\
 |\mathcal E(y)|&\le C\tau^2(1+|y|)+C(1+\tau|y|)^2 e^{-\Re y}.             \tag{1}
 \end{split}
\]
The estimate is uniform in \(k,\tau,t\). It retains the random price variation through \(\alpha\).

## A common contour for the label coordinates

For real \(y>0\), given the cutoff \(e^{-y}\), write \(U_i=y s_i,\ V_i=y r_i\). For each ordinary label the independent coordinate measures are
\[
            \frac{y e^{-(1-s)y}}{1-e^{-y}}\,ds\quad(0\le s\le1),
             \qquad y e^{-r y}\,dr\quad(0\le r<\infty).
\]
One distinguished label has \(s=1\) instead. Continue these same formulas to the sector, keeping \(s,r\) real. Each measure has mass one. With \(Y=\Re y,\ R=|y|\), their total variations are at most \(R/Y\le2\), since \(|1-e^{-y}|\ge1-e^{-Y}\). A mark is \(q^{1_{\{r_i>s_i\}}}\). Its single-label integral is \(m_0=1-d y e^{-y}/(1-e^{-y})\) for each ordinary label and \(m_1=1-d e^{-y}\) for the distinguished one. These have modulus at least \(1-C\tau>1/2\) everywhere in the sector. Divide each marked measure by its \(m_i\) to get complex one-label measures \(\mu_i\) of mass one and uniformly bounded variation.

The continuous price loss \(\alpha J_k\) in the Mellin identity is the sum over unordered pairs of the quantities \((\alpha y/k)L_{ij}\), where
\[
 L_{ij}=[\min(s_j,r_j)-s_i]_+ + [\min(s_i,r_i)-s_j]_+ .
\]
This follows by integrating the contribution from U label \(i\) already expired while label \(j\) is still doubly alive. In these coordinates the whole real formula thus continues holomorphically to the sector: the label integral is absolutely convergent locally, with \(\Re(\alpha y)>0\), and all ordering tests concern fixed real coordinates. In particular
\[
           G(y)=[1-(1+dy)e^{-y}]^{k-1}(1-d e^{-y})\,\Psi(y),                 \tag{2}
\]
where \(\Psi\) is the integrated pair product against the independent measures \(\mu_i\). The formula is holomorphic in \(t\) locally as well.

## Control of the true pair product

Let \(f_{ij}=\exp[-\alpha y L_{ij}/k]-1\). Then \(|1+f_{ij}|\le1\) and \(|f_{ij}|\le C\tau^2 R L_{ij}/k\). For fixed label coordinates, the absolute value of the sum over connected graphs on a specified vertex set of the products of their edge weights \(f_{ij}\) is at most the sum over its spanning trees of the products of \(|f_{ij}|\). Indeed fix distinct increasing edge ranks and assign each connected graph its minimal spanning tree by Kruskal's algorithm. The graphs giving one tree are exactly that tree plus any subset of the extra edges whose rank is greater than every rank on their tree path. Summing this interval of graphs inserts factors \(1+f_{ij}\) of modulus at most one.

For every edge, \(R L_{ij}\) is at most each of the two local bounds \(B_i=R[(1-s_i)+r_i]\), \(B_j=R[(1-s_j)+r_j]\). This uses \(\min(s_j,r_j)\le1\) and \(\min(s_j,r_j)\le r_j\), and the analogous bounds with the indices reversed. The integrals of \(B_i\) against \(|\mu_i|\) are bounded by an absolute constant, by the tilted exponential densities above, including the distinguished label. For example the first term at an ordinary label costs \(O(R/Y)\) after normalization and the second has an exponentially integrable tail at scale \(R/Y\).

The absolute two-label integral of \(R L_{ij}\) is at most \(C(1+R)e^{-Y}\). For an ordinary \(s_i\) bound the directed term by \(R(r_j-s_i)_+\); the relevant integral is at most
\[
   \frac{C R^3}{1-e^{-Y}}\int_0^1 e^{-(1-s)Y}
                       \int_s^\infty(r-s)e^{-rY}\,dr\,ds
    =\frac{C R^3 e^{-Y}}{(1-e^{-Y})Y^2}
    \le C'(1+R)e^{-Y}.
\]
The remaining coordinate masses are bounded. At distinguished \(s_i=1\) the bound is \(C'e^{-Y}\). Reverse the labels for the other directed term.

On each tree retain one specified edge for this last estimate, orient all other edges away from that edge, and bound each by the local \(B_i\) at its unique child. Integrating independently gives a bound \(C^l(1+R)e^{-Y}(C\tau^2/k)^{l-1}\) per tree on \(l\ge2\) vertices. Connected components on disjoint sites give an exact disjoint-polymer partition for \(\Psi\), with singleton channel supplied by the unused labels of mass one. By the \(l^{l-2}\) enumeration of labelled trees, the total absolute size-\(l\) activity containing a fixed site is at most \(C(1+R)e^{-Y}(C'\tau^2)^{l-1}\): use \(\binom{k-1}{l-1}\) for the remaining sites. With \(\tau_*\) small, ordinary site deletion, bounding the smaller-volume quotient by \(2^{l-1}\) inductively, gives site-deletion ratios of modulus distance from one at most \(C\tau^2(1+R)e^{-Y}<1/2\), uniformly over the sector. Summing their principal logarithms in a fixed site order supplies
\[
                     |\log\Psi(y)|\le C k\tau^2(1+R)e^{-Y}.
\]
For \(Y\ge Y_0\), expand the two explicit logarithms in (2) about one and use \(D=-e^y\log G/k\). This proves (1). For real \(y>0\), \(|G(y)|\le(1-e^{-y})^{k-1}\) directly since the marks have modulus at most one and \(\Re\alpha>0\).
