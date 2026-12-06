# Rooted edge and vacancy prices at a common radius

For a square-free graph \(H\subseteq Q_N\), let \(p\) be its fraction of retained edges and \(v\) the fraction of its geometric two-faces that are empty. Define \(Q_N(\lambda)=\max_H(p-\lambda v)\), for \(N\ge2\). Averaging uniform coordinate faces shows that \(Q_N(\lambda)\) decreases to \(Q_*(\lambda)\) for each fixed real \(\lambda\).

Fix a root \(x\). Choose uniformly an \(r\)-set \(R\) of axes and a uniform vertex \(Y\) of its face through \(x\), with \(2\le r\le N\). Let \(L_r^p\) be the probability that a uniform ambient edge from \(Y\) is retained, and \(L_r^v\) the probability that the square from \(Y\) on two distinct uniform ambient axes is empty. Write \(M_{N,r}(\lambda)=\max_{H,x}(L_r^p-\lambda L_r^v)\). Put \(b_j=2^{-j}\binom j{\lfloor j/2\rfloor}\). Then, simultaneously for **all real prices**,
$$
Q_N(\lambda)\le M_{N,r}(\lambda)
\le Q_r(\lambda)+\frac{1-r/N}{2}\min\{|\lambda|b_{r-2},\, b_{r-1}\}.
$$
In particular the local approximation error in this display is bounded independently of the price. Moreover for every \(r(N)\to\infty,\ 2\le r(N)\le N\),
$$
 \sup_{\lambda\in\mathbb R}|M_{N,r(N)}(\lambda)-Q_*(\lambda)|\longrightarrow0 .
$$
These statements transfer the optimization. They do not prove that a fixed positive price already caps the limiting density at one half.

## A coupling of both face sizes

For a geometric \(k\)-axis flag \(f\) valued in \([0,1]\), \(U_m^f(x)\) denotes its mean density in a uniform \(m\)-face through \(x\), \(k\le m\le N\). The flag may depend on the labelled axes, but its value on a geometric face must be independent of the corner used to describe it. To sample it, choose its \(k\) marked axes, then flip a random subset \(T\) of the other axes from the root, with \(|T|\sim\operatorname{Bin}(m-k,1/2)\). Given its size, \(T\) is uniform on the unmarked axes. Thus whenever \(m<N\),
$$
 |U_{m+1}^f-U_m^f|\le b_{m-k}/2 .
$$
Indeed the law of \(Z+B\), where \(Z\sim\operatorname{Bin}(m-k,1/2)\) and \(B\) is an independent fair bit, is the equal mixture of the law of \(Z\) and its unit shift. Half the sum of successive absolute differences of the binomial probabilities equals their maximum by unimodality. Multiplying by the mixture weight gives the stated total variation distance. The \(b_j\) are nonincreasing, by the same averaging identity.

Choose ordered distinct uniform axes \(i,j\) independently of \(R\), and write \(X=1_{i\notin R}\), \(Y'=1_{j\notin R}\). With \(x,H\) fixed we have the exact identities
$$
 L_r^p=\mathbb E U_{r+X}^p,\qquad L_r^v=\mathbb E U_{r+X+Y'}^v .
$$
In the second equality the enlarged face has axes \(R\cup\{i,j\}\); conditional on the two membership indicators, this is a uniform face of its size and the two marks are a uniform ordered pair therein. All its unmarked coordinates have independent fair bits. The square's value ignores the marked bits. The corresponding one-axis argument gives the first equality. The expectations here are over dimensions of **actual** enlarged faces. When \(r=N-1\), \(X+Y'\le1\), and when \(r=N\), both are zero; no undefined higher-dimensional term occurs.

Align both terms first at dimension \(r+X\). Only the vacancy moves, by at most \(b_{r-2}/2\) on the event \(Y'=1\). Alternatively align both terms at \(r+X+Y'\). Now only the edge statistic moves, by at most \(b_{r-1}/2\) on the same event. In either comparison the aligned objective is a convex combination of prices on genuine faces of size at least \(r\), hence at most \(Q_r(\lambda)\). Since \(\Pr(Y'=1)=1-r/N\), take the better bound. The lower inequality follows by averaging the root of a globally optimizing graph uniformly.

## Uniformity on the whole real price line

All the \(Q_m\) and their pointwise limit are 1-Lipschitz. On each compact price interval, pointwise monotone convergence is uniform (or use a finite mesh and the Lipschitz bound). For \(\lambda\le-3/4\), \(Q_m(\lambda)=-\lambda\) in every dimension \(m\ge2\), since \(4p\le3(1-v)\) by counting the occupied edges per square, and the empty graph attains equality.

For positive prices, \(Q_m(\lambda)\ge1/2\): retain direction \(i\) when the parity of all other coordinates is even. Each row is balanced and every square has two adjacent retained edges. As \(\lambda\to+\infty\), finiteness gives \(Q_m(\lambda)\downarrow p_m^{\mathrm{cov}}\), the optimum with no empty face. For completeness, \(p_m^{\mathrm{cov}}\le 1/2+1/(2\sqrt m)\). Give retained incidences signs \(X_i=+1\), others \(-1\). The mean of \(X_iX_j\) over the four corners of any square is zero if the square has one, three, or two adjacent retained edges, and \(-1\) for two opposite retained edges. Thus for a covered square-free graph \(\mathbb E(\sum_i X_i)^2\le m\), giving the cap by Cauchy–Schwarz. Given \(\varepsilon>0\), first choose \(m\) large enough for this cap to be at most \(1/2+\varepsilon\), then \(\lambda_0\) large enough that \(Q_m(\lambda_0)\le1/2+2\varepsilon\). For all \(n\ge m,\lambda\ge\lambda_0\), \(0\le Q_n(\lambda)-Q_*(\lambda)\le2\varepsilon\). Together these three regions prove uniform convergence of \(Q_n\) to \(Q_*\) on \(\mathbb R\). Since \(b_j\to0\), the two-sided local bound gives the uniform claim for \(M\).

## Direction-weighted version and its scope

The adjacent-dimension total variation bound remains valid with **any fixed distribution on the \(k\) ordered marked axes**, by conditioning on their identities before choosing the uniform unmarked labels. To align an axis-dependent edge price with a pair price on the same face, one useful compatible rule is to give \(i\) any law and then choose \(j\ne i\) uniformly. The common \(m\)-face experiment first samples \(i\), then a uniform rooted \(m\)-face containing \(i\); within this face compare its direction-\(i\) edge density with its average empty-square density over pairs \(ij\). Equivalently one can first draw \(i,j\) and then draw a uniform \(m\)-face containing the pair. These two orders give the same law by symmetry of the \(N-1\) axes other than \(i\). The preceding coupling, including its minimum of two errors, therefore gives the same **upper** bound with the finite marked price \(\max_{G,i}(p_i-\lambda\sum_{j\ne i}v_{ij}/(m-1))\) in place of \(Q_m\). Its restriction monotonicity follows by taking faces that contain the distinguished axis and averaging their locations. Arbitrary incompatible row and pair weights do not justify substituting the isotropic \(Q_m\) in this argument.

## A fixed-radius obstruction even after pricing vacancy

The construction in `local_radius_criterion.md` gives a matching limitation on the scope of these tests. For a vertex \(y\) write \(p_y=d_H(y)/N\), and let \(v_y\) be the fraction of direction pairs on which its square is empty. For every fixed integer \(r\ge1\) and every fixed \(\lambda\ge0\),
$$
 \liminf_{N\to\infty}\max_{H,x}\min_{\mathrm{dist}(x,y)\le r}
 (p_y-\lambda v_y)\ \ge\ \frac12+\frac1{9[r+2\lambda(r+1)]}.
$$
The extrema are taken over square-free graphs. Hence a nonnegative normalized average of these pointwise prices over one fixed-radius ball cannot certify a half bound either, even if its vertex weights are chosen adaptively within the ball.

To see the improvement from keeping most relevant faces odd, recall the construction: \(k=t^2\) outer directions with \(t\) a power of two, a regular outer graph of degree \((k+t)/2\) with every square odd, and balanced inner blocks of sizes \(s_i\in\{\lfloor N/k\rfloor,\lceil N/k\rceil\}\). Set \(c=\lceil N/k\rceil\). Within each block, call an axis bad at \(y\) when its inner edge is absent at the block vertex. At block weight zero no axis is bad; at weight one at most \(s_i/2\) are bad, and at weight \(w_i\ge2\) all \(s_i\) axes together contribute at most \(s_iw_i/2\). There are at most \(cr/2\) bad axes in the ball. For a pair of good axes in distinct blocks both inner edges remain present after the other axis is flipped. All four edge flags of the new square therefore equal the four flags of the projected outer square, so it has one or three retained edges.

Even the fraction of *all non-odd squares* at \(y\) is consequently at most
$$
 2\,\#\{\mathrm{bad\ axes}\}/N+
 \frac{\sum_i\binom{s_i}2}{\binom N2}
 \ \le\ \frac{cr}{N}+\frac{c-1}{N-1}.
$$
Together with the degree bound from the construction, at **every** vertex in the ball we have
$$
 p_y-\lambda v_y\ge
 \frac{\lfloor N/k\rfloor}{N}\left(\frac{k+t}2-\frac r2\right)
 -\lambda\left(\frac{cr}{N}+\frac{c-1}{N-1}\right).
$$
With \(B=r+2\lambda(r+1)\), let \(t\) be the least power of two at least \(3B/2\), so \(3B/2\le t<3B\). Pass to the lower limit in \(N\). The excess is at least \((t-B)/(2t^2)\ge1/(9B)\), again because \((2t-3B)(t-3B)\le0\). This positive fixed-radius obstruction and the preceding uniform growing-radius equivalence have different orders of quantification.

## An exact common face using two adjacent radii

There is a positive averaging rule that removes the discrepancy between the edge and vacancy face dimensions. Keep the vacancy observations at radius \(r\). At a root in \(Q_N\), set
\[
 \widetilde L_r^p
 =\frac{r-1}{N-1}L_r^p+\frac{N-r}{N-1}L_{r+1}^p.
\]
At \(r=N\) the second observation is omitted. Let \(D=|R\cup\{i,j\}|\), with \(R\) uniform of size \(r\) and \(i,j\) uniform distinct ambient axes. For each fixed graph and root,
\[
 (\widetilde L_r^p,L_r^v)=\mathbb E\,(U_D^p,U_D^v).
\]
Consequently this local price is at most \(\mathbb E Q_D(\lambda)\le Q_r(\lambda)\) for every real price, with zero alignment error. Its maximum over graphs and roots is at least \(Q_N(\lambda)\), by averaging the root of a maximizing graph. These statements compare the full finite objectives. The unrestricted limiting value still requires a separate bound.

For the general identity, let \(\mu_r^k\) be the distribution of the size of the union of a uniform \(r\)-set \(R\) and an independent uniform \(k\)-set of marked axes \(K\). Conditional on both sets having union size \(d\), adding a new uniformly chosen mark outside \(K\) increases \(d\) with probability \((N-d)/(N-k)\). Extending \(R\) by a uniform axis outside \(R\) increases \(d\) with probability \((N-d)/(N-r)\). For \(0\le k\le r<N\), these probabilities give the identity of probability measures
\[
 \mu_r^{k+1}
   =\frac{r-k}{N-k}\mu_r^k
    +\frac{N-r}{N-k}\mu_{r+1}^k.
\]
At \(r=N\) all measures are point masses at \(N\). At the level of actual labelled sets, the same identity holds before either old set is averaged. For any real score of the union, extending the marks is the stated mixture of extending the radius set and keeping the union fixed. Indeed each new axis outside the union has equal probability in the two procedures after scaling by the mixing weight, and every remaining choice leaves the union unchanged. The Lean module `RootedDimensionAlignment` expresses this argument by finite sums over absent axes. Applying the identity to the bounded sequence \(U_d^p\) gives the two-radius formula. More generally, for any finite list of uniformly sampled geometric flags of orders up to \(b\le r\), iteration aligns every component with the common dimension law \(\mu_r^b\). An order-\(k\) component uses a convex combination of its ordinary observations at radii from \(r\) to \(\min(N,r+b-k)\). Every signed linear objective of these aligned flags is therefore exactly a mixture of actual face objectives. Axis-labelled flags may use their labels in the evaluation; the sampling of the marked sets in this statement is uniform.

## A shorter error bound when both observations must use the same radius

Use a uniform random radius from \(\{k,\ldots,R\}\), where \(2\le k\le R\le N\), and put \(w=R-k+1\). Let \(\overline M\) maximize the resulting mean pointwise price over graphs and roots. Then
\[
 Q_N(\lambda)\le\overline M
 \le Q_k(\lambda)+\frac{\min(1,|\lambda|)}{w}.
\]
This gives an error of order \(1/w\) without assigning different averaging rules to the two observables. A window of length comparable to \(k\) improves the order of the earlier dimension-alignment error from \(k^{-1/2}\) to \(k^{-1}\).

Here is an exact computation of the total variation distance used in the proof. Write \(P,Q\) for the two averaged dimension laws of \(r+X\) and \(r+X+Y'\), respectively, with \(r\) now uniform on the window. In the natural coupling, the mass that moves from \(s\) to \(s+1\) is \(c_s/w\), where
\[
 c_s=\mathbf1_{k\le s\le R}\frac{s(N-s)}{N(N-1)}
       +\mathbf1_{k\le s-1\le R}\frac{(N-s+1)(N-s)}{N(N-1)}.
\]
Terms outside the dimension range have zero mass. At interior indices \(k+1\le s\le R\), this is \((N+1)(N-s)/(N(N-1))\), which decreases with \(s\) and is at most one for \(k\ge2\). The right endpoint term is at most its preceding interior term; the left endpoint can only create an initial maximum or a single rise. A singleton window has at most two nonzero entries. Thus the whole sequence, extended by zero, is unimodal and \(\max_s c_s\le1\). Since \(P(s)-Q(s)=(c_s-c_{s-1})/w\),
\[
 d_{\mathrm{TV}}(P,Q)=\frac{\max_s c_s}{w}.
\]
Aligning the price at either of the two dimension laws now proves the displayed bound, with the factor \(\max_s c_s\) available in the numerator. Uniformly averaging over the root again gives the lower bound.

The \(1/w\) scale is essentially best possible for an argument that compares these two *dimension laws* without using the graph. For any probability law on the radii \(k,\ldots,R\), the mean dimension shift equals \(1-\mathbb E r/N\), whereas both dimensions lie in \([k,\min(N,R+2)]\). The range bound for total variation therefore gives \(d_{\mathrm{TV}}\ge (1-R/N)/(w+1)\). This does not give a lower bound on the error for graph-specific flags.
