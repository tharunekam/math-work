# An explicit ambient neighborhood of every C298 two-ray segment

For the original sixteen-site Vega graph, let ℒ be the union of the normalized segments between any pair of the 14,367 primitive original C298 rays. This defines 103,198,161 segments. Every probability vector within total variation distance

$$
g=\frac1{17834362758851513548800000000000000000000000000000}
$$

of ℒ has a physical half of unordered energy at most 1/50. Equality holds exactly on complete balanced five-part pentagons. The nearby probability vector may lie outside C298.

The input concerning ℒ is the exact inequality and physical equality classification in `Pole-298-all-segments.md`. The independent degree-free thick-core theorem at worker commit `ab193554dc168e53c14ac59281f02310ee8cff73` applies when a completely joined pentagon core has each class mass above 19/115, even with unrestricted masses elsewhere.

## A direct degree-two separation bound

Write an arbitrary segment in unnormalized form $w(t)=(1-t)x+ty$ for $0\le t\le1$ and let $M(t)$ be its mass. Normalization traverses the full probability segment. The maximum mass of an original primitive endpoint is $B=280$. Put $H=2000B^2$.

A minimizing half always has a doubled selection that saturates a subset of coordinates, partially fills one additional coordinate and leaves all others empty. Moving mass between two unsaturated coordinates while holding their sum fixed gives a concave quadratic on an edge of the graph and a linear function on a nonedge. Moving to an endpoint preserves or improves the cost until at most one coordinate is unsaturated.

For a fixed full subset and partial vertex, the doubled selector $z(t)$ is an integer affine vector. Its partial entry is $M(t)-2\sum_{j\text{ full}} w_j(t)$. The constraints on that entry are two linear inequalities. Write $A$ for the physical adjacency matrix and put

$$
D_z(t)=4 M(t)^2 -25 z(t)^{\mathsf T}A z(t).
$$

The largest feasible $D_z(t)$ equals $200M(t)^2$ times the normalized sparse-half deficit. Even at an endpoint where a particular partial selection is infeasible, the vector has $\lVert z\rVert_1\le 3B$, since the total of the full entries is at most $2B$ and the partial entry has absolute value at most $B$. Thus $\lVert z'\rVert_1\le6B$. The constant, linear and quadratic coefficients of $D_z$ are bounded in absolute value by $229B^2$, $908B^2$, and $904B^2$, respectively. All differences of two such quadratics, their stationary equations, the linear feasibility guards, the parameter endpoints and the linear equations for a core class of mass exactly $M(t)/6$ have coefficient bound $H$.

Consider the closed parameter set on which each complete pentagon core has at least one of its five masses at most $M(t)/6$. The normalized deficit is positive throughout this set. Indeed, the segment's exact equality classification would otherwise give a core with all five masses $M(t)/5$. Partition the parameter interval at the feasibility boundaries, the core boundaries, and the crossings between distinct candidate quadratics. On each resulting interval the largest feasible $D_z$ is a fixed quadratic. Its positive minimum on the closed set occurs at an interval boundary or a stationary point; an identically constant piece can use an endpoint. The envelope is continuous, as is also immediate from the mass-transfer bound below.

At this minimizer $t$, one has $P(t)>0$ for an integer quadratic $P$ with coefficients bounded by $H$. The parameter is a root of a nonzero linear or quadratic with the same coefficient bound. If $t$ is rational, its reduced denominator is at most $H$, giving $P(t)\ge H^{-2}$. If it is quadratic irrational, write $aX^2+bX+c$ for its primitive minimal polynomial and $t'$ for its conjugate. Then $|a|\le H$, $|t'|\le1+H\le2H$, and $|P(t')|\le12H^3$. The resultant is a nonzero integer, so $|a|^{\deg P}|P(t)P(t')|\ge1$. This gives $P(t)\ge1/(12H^5)$. Division by $200M(t)^2$ proves a normalized deficit of at least $g=1/(2400B^2H^5)$.

## Moving the weights

For probability vectors differing by total variation $r$, trim a minimizing feasible half to the common capacities. The removed mass is at most $r$. Refill the new capacities to half mass. Every infinitesimal insertion sees total selected mass at most 1/2, so unordered energy rises by at most $r/2$. Interchanging the vectors gives the two-sided estimate.

In the closed parameter set, a perturbation by at most $g$ retains deficit at least $g/2$. At every other parameter there is a fixed complete core whose five class masses are all greater than 1/6. Each class loses at most the total variation distance. Because $g<1/690=1/6-19/115$, the thick-core theorem applies and gives precisely the same physical equality criterion.
