# Exact distance to a constant-coordinate family

Let $w$ be a nonnegative weighting of total one on the original sixteen vertices. For an allowed support $S$ and a nonempty exceptional set $J\subset S$, let $O=S\setminus J$ have $q>0$ vertices. The model permits arbitrary masses on $J$, one common mass on $O$, and zero weights off $S$. Define

$$\mu=\frac{1-\sum_{j\in J}w_j}{q}.$$

Its exact distance from $w$ in the sum of absolute coordinate differences is

$$D_{S,J}(w)=\sum_{k\notin S}w_k+\sum_{k\in O}|w_k-\mu|.$$

A nearest weighting keeps $w_j$ on every exceptional vertex and places $\mu$ on each vertex of $O$. For another candidate with common value $b$, its mass summed over $J$ differs from the original mass there by $q|b-\mu|$ in absolute value. Its absolute differences on $J$ sum to at least that amount. Changing the common value from $\mu$ to $b$ can reduce the sum of absolute differences on $O$ by at most $q|b-\mu|$, by the triangle inequality at each site. The outside contribution is fixed. This proves the formula even when a weight vanishes.

For two exceptional sites, take the certified per-support upper bound $B_S$ from the table of per-support maxima in the same directory. For every original sixteen-vertex weighting,

$$m(w)\le \min_{S,J}\left(B_S+\tfrac14 D_{S,J}(w)\right),$$

where $S$ ranges over the 108 checked supports and $J$ over their unordered vertex pairs. The estimate follows by transferring a half from a nearest point, using the trim-and-refill argument in the main proof. It gives a computable sufficient test on unrestricted input weights. On the full original support alone, it suffices for some pair to leave the sum of deviations of the other fourteen sites from their own mean at most $23/13100$.
