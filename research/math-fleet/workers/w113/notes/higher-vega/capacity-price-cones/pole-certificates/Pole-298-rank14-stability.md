# Quantitative stability on the rank-fourteen residual cone

Let $Q$ be the convex hull of the normalized 49 residual generators in `Pole-298-final49-face.md`. For every $w\in Q$, write $\eta=1/50-\beta(w)$ for its deficit. Some balanced complete weighted pentagon $b$ on the physical graph satisfies
$$
d_{\rm TV}(w,b)\le
14\sqrt{15000\eta}
+14\sqrt{1200(\eta+7\sqrt{15000\eta})}.
$$
The formula gives quantitative information near the maximum. Every probability vector at TV distance at most $3/10^{23}$ from $Q$, including points elsewhere in the original sixteen-site simplex, satisfies $\beta\le1/50$. Equality holds exactly for the complete balanced pentagons.

On each certified cone compute the actual normalized nonnegative coefficients in the expected selector deficit. For a diagonal residue $R_{ii}$ this is $R_{ii}/(200LM_i^2)$, where $L$ is the number of equally likely selector assignments. For an unordered off-diagonal pair it is $2R_{ij}/(200LM_iM_j)$. The smallest strictly positive coefficient is $1/15000$ at the root. For the four secondary cones it is respectively $1/50$, $1/100$, $1/1200$ and $1/100$ in the order recorded in the certificate.

The normalized rank-fourteen cone admits a representation with at most fourteen positive convex coefficients. Retain just the coefficients strictly above $t=\sqrt{15000\eta}$. Any positive root quadratic term between two retained generators, including a diagonal term, would give expected deficit greater than $\eta$, exceeding the deficit of the actual optimum. Thus the retained support is contained in a zero clique. Removing the other coefficients and renormalizing changes the probability vector by at most $14t$ in total variation. When $14t\ge1$ the claimed distance bound is already trivial. Otherwise some coefficient is retained.

If the first clique is terminal, it already describes balanced probability vectors. Otherwise the renormalized vector lies in one of the four genuine secondary cones. Its deficit is at most $\eta+7t$, because the sparse-half minimum is $1/2$-Lipschitz in total variation. Its inherited representation still uses at most fourteen coefficients. Repeating the truncation there with $u=\sqrt{1200(\eta+7t)}$ puts the retained, renormalized result in one of the eight balanced pieces. This costs at most another $14u$ in total variation, and if $14u\ge1$ the original claim again follows from the unit diameter. This proves the displayed bound.

Let $\eta_0=3/10^{23}$. If $\eta\ge\eta_0$, every vector at TV distance at most $\eta_0$ from $w$ retains a strictly positive deficit by Lipschitz continuity. If $\eta<\eta_0$, the first truncation has $t<7/10^{10}$ and the second has $u<1/405$. Consequently any vector at TV distance at most $\eta_0$ from $w$ lies at distance less than $14(7/10^{10}+1/405)+\eta_0<4/115$ from a balanced complete pentagon. The same five physical classes each retain mass above $1/5-4/115=19/115$. The degree-free thick-pentagon-core theorem at `ab193554dc168e53c14ac59281f02310ee8cff73` gives the inequality and exact equality statement.
