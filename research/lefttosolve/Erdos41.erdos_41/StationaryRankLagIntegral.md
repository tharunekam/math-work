# Critical logarithmic lag modulus of stationary rank quantiles

Take a stationary physical tangent law \(\Pi\) as in
[StationaryTangents.md](StationaryTangents.md), under the hypothesis of
an infinite cubically bounded integer \(B_3\) row. For a tangent
\(\mu\), let \(Q(t)=\inf\{y:\mu([0,y])\ge t\}\) be its rank quantile.
No stationarity or convergence for a single chosen \(Q\) is assumed.
The input results are the finite expected \(2/3\)-energy of \(\mu\)
on each compact interval away from zero and the almost-sure
singularity of \(\mu\). The latter's rank-slope transfer is given in
[StationaryRankSlopeCollapse.md](StationaryRankSlopeCollapse.md).

For \(0<\alpha<\beta<\infty\) and \(H=\alpha/2\), define
\(D_+(t,h)=Q(t+h)-Q(t)\) and \(D_-(t,h)=Q(t)-Q(t-h)\).
Each sign satisfies the critical rank-lag estimate
\[
 \mathbb E_\Pi\int_\alpha^\beta\int_0^H
       \left(\frac{h^{3/2}}{D_\pm(t,h)}\right)^{2/3}\frac{dh}{h}\,dt
 <\infty . \tag{1}
\]
The finite energy and singularity therefore place both one-sided rank
increments in the range
\[
 h^{3/2}=o(D_\pm(t,h)), \qquad D_\pm(t,h)=o(h)
 \quad (h\downarrow0) \tag{2}
\]
for almost every \(\mu\) and Lebesgue-almost every \(t>0\).

In fact a pointwise endpoint correction is necessary. For each such
profile and rank, both one-sided increments satisfy
\[
 \limsup_{k\to\infty}
 \frac{D_\pm(t,2^{-k})}{2^{-3k/2}\,L_k}=\infty
 \quad\text{whenever } L_k>0,\ \sum_k L_k^{-2/3}=\infty. \tag{3}
\]
In particular no eventual upper bound
\(C h^{3/2}(\log(1/h))^{3/2}\) is possible, even at dyadic \(h\).
The same conclusion holds with the logarithm replaced by a product of
any fixed number of successive iterated logarithms. Equation (3) is
simultaneous for every such envelope at every rank where (1) is
pointwise finite.

To prove (1), the uniform upper and lower cumulative cube-root estimates
for the tangents put all \(Q(t)\) with
\(\alpha/2\le t\le\beta+\alpha/2\) in a common compact interval
\(J\subset(0,\infty)\). The quantile pushes Lebesgue measure on the
positive rank line forward to \(\mu\), as seen by testing initial value
intervals. The integrand on the left of (1), with respect to \(dh\), is
exactly \(D_\pm(t,h)^{-2/3}\). Both changes of variables
\((t,h)\mapsto(t,t\pm h)\) have Jacobian of absolute value one.
Consequently each sign's integral is bounded by
\(\iint_{J^2}|x-y|^{-2/3}\,d\mu(x)d\mu(y)\). Its expectation is finite
by the stationary pair-energy theorem.

For almost every profile and rank, the integral at that rank is
finite for both signs. Since \(D_\pm(t,h)\) is nondecreasing in \(h\),
\(hD_\pm(t,h)^{-2/3}\le\int_0^h D_\pm(t,s)^{-2/3}\,ds\to0\).
This proves the first part of (2). For the other part, the quantile is
strictly increasing because \(\mu\) has no atoms, and is differentiable
at almost every rank. Its values lie in a Lebesgue-null set for
almost every rank because its pushforward is singular. The
one-dimensional monotone area inequality
\(\int_E Q'(t)\,dt\le |Q(E)|\), applied on the preimage of this null
set, implies \(Q'(t)=0\) at almost every rank. This gives both
\(o(h)\) statements.

Finally integrate over each interval
\([2^{-k-1},2^{-k}]\). Monotonicity gives the lower bound
\(2^{-k-1}D_\pm(t,2^{-k})^{-2/3}\) on that integral. Summability
and the assumed divergence of \(\sum L_k^{-2/3}\) rule out every
eventual finite upper bound in (3). These are rank-coordinate
consequences of the existing critical physical energy; the original
integer cubic existence question remains open.
