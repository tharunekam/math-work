# Effective weighted local-density and stability throughout the mass interval

Write \(\beta_q(G)\) for the least unordered edge mass of a fractional set of mass \(q\) in a finite triangle-free graph with positive vertex masses summing to one. Normalize \(D(G)=\sum_vw_v(1/3-d(v))_+\). Retain \(M,D_M,g\) from the [explicit global half theorem](Explicit-global-subthreshold.md), and set \(g_* = g/10,\ \kappa_*=g_*^2/16\). The common decimal lower bound \(\kappa_0=10^{-10^{10^{133}}}\) is still smaller than \(\kappa_*\): the bound \(\log_{10}(\kappa_*^{-1})<M^{3/2}\) absorbs the additional 2 in the logarithm.

**Theorem.** Suppose \(\delta(G)\ge1/3-g_*\) or \(D(G)\le\kappa_*\). For every \(q\) with \(|q-1/2|\le1/12500\) one has
\[
                       \beta_q(G)\le L(q)=(5q-2)/25.
\]
Equality for any such \(q\) characterizes the complete balanced five-cycle blow-ups, up to zero mass. If \(\beta_q(G)\ge L(q)-e\) with \(0\le e\le1/4000000\), some actual five-part partition has at most \(40e\) unordered edge mass missing between consecutive parts, at most \(1200e/199\) extra edge mass, and each part differs from \(1/5\) by at most \(425e\). The total edit mass is at most \(47e\). Under the pointwise degree assumption the original graph in this near-extremal range also maps to \(C_5\). The same map conclusion holds under the mean assumption when its actual minimum degree is at least \(31/100\). In an ordinary graph a set of \(\lfloor qn\rfloor\) vertices attains the upper bound \(L(q)n^2\); equality for the discrete minimum requires and suffices that the blow-up be balanced and complete and \(qn\) integral.

The [degree-free local-density theorem](Mean-shortfall-local-density.md) proves these mass, deficit and equality estimates whenever deleting at most \(10^{-6}\) unordered edge mass gives a \(C_5\)-mappable graph. Its separate transport estimate proves that \(\beta_{1/2}<1/50-b\), with \(b=99/10^7\), forces \(\beta_q<L(q)-1/4000000\) throughout the interval. It therefore suffices to produce this edit in the single branch \(\beta_{1/2}\ge1/50-b\).

## A strengthened numerical inverse for a nearly cyclic graph

Suppose deleting unordered mass \(\xi\le10^{-42}\) from a finite triangle-free graph \(G\) makes it a subgraph of an ordered cyclic host \(K\) on the same weights with \(D(K)\le10^{-42}\). Assume \(\beta_{1/2}(G)\ge1/50-b\). We show that removing less than \(2.2\cdot10^{-7}\) unordered edge mass from \(G\) leaves a spanning graph mapping to \(C_5\). This uses no lower bound on individual degrees of \(G\).

Apply the light-column cuts and symmetrization at the start of the [cyclic mean-deficit proof](endpoint/Mean-deficit-cyclic-halves.md), with cutoff \(\sigma=10^{-18}\) and \(\tau=D(K)/\sigma\le10^{-24}\). For precision, all partial columns are first ordered into singletons. If a full column has a site of weight below \(\sigma\), break an adjacent site pair at that site, then order the resulting path. The total unordered deletion is at most \(\sigma\). On all remaining full columns each site has weight at least \(\sigma\). The sum over these columns of their local shortfall divided by \(\sigma\) is at most \(\tau\); the three opposite degree equations bound the sum of the differences of opposite site masses by \(9\tau\). Averaging opposite partners costs at most \(5\tau\) in total variation, retains each phase total and keeps all six full-site degrees within \(\tau\) of \(1/3\). Denote the new weighted host by \(H\), with ordered edge density \(\rho\), independence ratio \(\alpha\) and total remaining full-column mass \(P\). Set
\[
        \Theta=995/10^8,\qquad \Phi=996/10^8.
\]
Thus \(\Theta=9.95\cdot10^{-6}\), \(b+\xi+\sigma+5\tau<\Theta<\Phi<10^{-5}\), and \(\beta(H)\ge1/50-\Theta\). The Razborov inversion in the cyclic proof gives \(\alpha\le2/5+7\Theta\), and \(\rho>3/10\). Here the latter estimate can also be read from \(\rho\ge1/3-D(K)-2\sigma-10\tau\).

A remaining full column of mass \(p\ge1/2\) is impossible. The heavy-column repair in the mean-deficit proof gives a locally tight weighting within \(10\tau\). Its upper bound \(399/20000\) is strictly below \(1/50-\Theta-10\tau\). For a full column of \(p<1/2\), make its three exterior masses exactly tight at cost at most \(3\tau/2\) in total variation, keeping this column's internal weights fixed. Its updated graph has \(\beta\ge1/50-\Phi\) and \(\alpha\le2/5+7\Phi\). Write \(x\ge y\ge z\) for the phase masses, \(u=x+y\).
 
If \(u\ge1/3\) and \(x+z<1/3\), the independent exterior-base bound gives \(x<7/30+7\Phi\) and a half costs at most \(x/12\). For \(x+z\ge1/3\) the other selector costs at most \((7/12)^2/24\). Both contradict the repaired lower bound. For \(49/200\le u\le1/3\), the rational exterior-base mixture has unperturbed upper \(H_0(u)<1/50-1/70000\). The density and degree caps add at most \(7\Phi(\lambda(1-\lambda)o+\lambda^2/2)<27\Phi/100\), since \(\lambda<1/10\), \(o<1/3\). On this locally tight weighting the other degrees need only be bounded by the independence ratio: its density is at most \(2/5+7\Phi-p/15\). As \(127\Phi/100<1/70000\), this case also contradicts the half lower bound. These are the actual local estimates of the [strengthened cyclic recognition proof](Subthreshold-Andrasfai-recognition.md); exact degree at other columns is unnecessary. Thus every remaining full column has \(u<49/200\).

For an unambiguous seam the midpoint bound already gives \(\beta(H)\le\rho^2/8\). If its terminal column is ambiguous, use its two largest phase masses and let \(u\) be their sum. The physical midpoint identity in the mean-deficit proof gives
\[
 \beta(H)\le F(\rho,2\tau),\quad
 F(r,a)=\{r^2+[(u-r+1/3+a)_+]^2/3\}/8,\quad
 \rho\le R_u+7\Theta+\tau,\quad R_u=2/5-u/15.
\]
For \(3/10\le r\le1/2\), \(0\le u<49/200\) and \(0\le a\le2\tau\), the function increases in \(r\), its \(r\)-slope is at most \(1/8\), and its \(a\)-slope is at most one. Consequently \(\beta(H)\le I(u)+7\Theta/8+3\tau\), where
\[
        I(u)=\{(2/5-u/15)^2+[(16u-1)_+/15]^2/3\}/8 .
\]
On \([1/16,49/200]\) this function is convex and both endpoint values are below \(1/50-2/100000\). Since \(15\Theta/8+3\tau<2/100000\), that interval cannot contain \(u\). On \([0,1/16]\) the exact first term gives \(I(u)\le1/50-u/152\); hence \(u\le152(15\Theta/8+3\tau)<0.003\). Substituting \(r=39/100\) into the increasing \(F\) contradicts the lower bound if \(\rho\le39/100\). So \(\rho>39/100>u+1/3+2\tau\) and the correction vanishes. In both seam cases
\[
  \rho\ge\sqrt{4/25-8\Theta}\ge2/5-11\Theta,\qquad
  \rho\le2/5+7\Theta-(1/15-\tau)P,\qquad P<271\Theta<0.0027 .
\]

Choose the cheapest adjacent pair in each remaining full column on the symmetric weights. Its edge mass is \(\min(xy,xz,yz)/4\le p^2/36\). The sum over columns is at most \(P^2/36\). Return to the original weights. Since a change of total variation \(v\) changes any predetermined unordered pair event by at most \(v\), the price of this same deletion on the original weights is at most \(P^2/36+5\tau\). Each physical vertex loses at most \(P\) weighted degree from all of these particular last deletions, because its column mass was unchanged. After ordering the newly broken paths, the resulting host \(F\) maps to an Andrásfai graph. All original edges of \(G\) outside it have total mass bounded by
\[
                   \omega=\xi+\sigma+5\tau+P^2/36<2.03\cdot10^{-7}.
\]

Let \(B\) consist of vertices whose initial \(K\)-degree is below \(1/3-0.001\) or which lost more than \(0.001\) degree in the first light-column cuts. Its mass is at most \(1000D(K)+2000\sigma<3\cdot10^{-15}\). Topological ordering only adds eligible edges apart from the pairs explicitly removed. Every other vertex has degree in \(F\) at least \(1/3-0.002-P\). After deleting \(B\) and renormalizing the remaining capacities, all degrees exceed \(8/25\). The normalized half minimum on this induced \(F\) is at least \(1/50-b-\omega-w(B)/2>1/50-1/80000\), by clipping and refilling on a fixed enlarged graph. The [minimum-degree \(8/25\) Andrásfai recognition theorem](Subthreshold-Andrasfai-recognition.md) now maps the entire remaining graph to \(C_5\). In the original \(G\), erase the edges outside \(F\) and those incident to \(B\), of total mass \(\le\omega+w(B)<2.2\cdot10^{-7}\). Isolated vertices may take any colour.

## Global application and the original vertices

In the mean-shortfall case remove the vertices with \(d(v)<1/3-g_*/2\), of mass \(s\le g_*/8\), and renormalize the rest. Under the pointwise hypothesis take \(s=0\). The remaining graph \(G'\) has minimum degree at least \(1/3-g_*\) and \(\beta(G')\ge\beta(G)-s/2\).

Apply the [nonedge codegree alternative](Explicit-global-subthreshold.md) to a maximal triangle-free completion on this remaining vertex set. In its small-codegree branch the original full vertex set, read with its actual weights, is within \(\xi\le4.52\cdot10^{-43}\) edge deletions of a cyclic host with mean shortfall \(<10^{-42}\). The initial exceptional mass \(s\) and its original incident edges are included in this bound. Under the pointwise hypothesis \(D(G)\le g_*\) suffices for the same calculation. Apply the preceding strengthened cyclic inverse to the original half lower bound.

In the large-codegree branch \(G'\) maps into a triangle-free host on at most \(M\) vertices. Apply the [bounded-host polytope argument](Below-one-third-bounded-hosts.md) at actual deficit \(g_*\). The total weight of its lower-height vertices is \(t\le3D_Mg_*\le1/40000000\). The top-face weights cost at most \(t\) in total variation. Hence their positive support has exact minimum degree \(1/3\) or greater and half minimum at least \(1/50-b-(s+t)/2>1/50-1/100000\). The [closed-degree inverse](Closed-one-third.md) maps it to \(C_5\). The originally removed mass \(s\) and the omitted original good mass at most \(t\) together cost less than \(10^{-6}\) unordered edge deletions; all remaining physical edges respect the map. This avoids requiring exact degree or five-cycle adjacency on the exceptional vertices.

Either case gives the edit required to apply the [local-density interval and stability theorem](Mean-shortfall-local-density.md), proving the claimed assertions at all masses. For the all-vertex map if \(\delta(G)\ge31/100\), restore the deleted edges after this initial five-cycle partition: its spanning graph has half minimum at least \(1/50-b-10^{-6}\), with \(b+10^{-6}<1/80000\) and \(3/10+206(b+10^{-6})<31/100\). Apply the final [edge-restoration lemma](Subthreshold-Andrasfai-recognition.md).

[Exact rational checks for the perturbed inequalities](endpoint/verify_effective_mass_interval.mjs) · [Replay](endpoint/effective-mass-interval-replay.json).
