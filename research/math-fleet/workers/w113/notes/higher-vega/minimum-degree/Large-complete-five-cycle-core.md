# Sparse halves when a complete five-cycle core has mass at least 39/40

Suppose a finite triangle-free graph with positive vertex weights summing to one contains an induced complete five-cycle blow-up on mass \(1-t\), where \(0\le t\le1/40\). The five core classes may be unbalanced. For every \(|q-1/2|\le1/12500\) the graph satisfies the sharp bound \(\beta_q\le L(q)=(5q-2)/25\), with equality only for the balanced complete five-cycle. The ordinary \(\lfloor qn\rfloor\) bound follows by two-coordinate transfer. In particular this gives a degree-free weighting region on every original Vega support with at least \(39/40\) of its mass on a single physical pentagon. A core which itself is a blow-up also qualifies.

Write \(C_0,\ldots,C_4\) for the core. Every outside vertex sees vertices in an independent set of core labels, since consecutive core classes are completely joined. Every independent set of five-cycle labels is contained in a neighbourhood of a label. Assign any such label to each outside vertex. All original edges outside the complete five-cycle template of this partition now have both endpoints outside the core. Let \(F\) be their unordered mass; \(F\le t^2/2\). Put \(M\) equal to the total missing compatible mass of the same template.

The degree-free half transport in [the local-density argument](Mean-shortfall-local-density.md) handles the entire interval strictly if \(\beta_{1/2}<1/50-99/10000000\). Otherwise deleting the extra edges leaves a five-cycle-mappable graph with half minimum at least \(1/50-\theta\), where
\[
            \theta=99/10000000+t^2/2\le 99/10000000+1/3200 .
\]
The independence and five-size calculation in [five-cycle stability](Five-cycle-stability.md) uses only this bound. The whole five class sizes lie between \(1/5-2s\) and \(1/5+3s\) for \(s\le20\theta/3\). In particular they all lie in \([195/1000,207/1000]\), and each original core class has mass at least \(17/100\).

For each outside-template edge the two endpoint labels have a common compatible core class. Every vertex in that core class is missing its edge to at least one endpoint by triangle-freeness. Charge the corresponding weighted triples to such missing edges between the exceptional set and the core. A fixed missing edge can receive charges only from extra edges at its outside endpoint, whose total outside-neighbour mass is at most \(t\). Consequently
\[
                    (17/100)F\le tM,\qquad F\le (5/34)M .
\]
Unlike a count over both endpoints of an arbitrary missing edge, this estimate uses the untouched complete core and therefore charges a given missing edge on only one side.

For each of the ten directed edges \(i\to j\) use the full class \(i\), the full class \(k\) nonadjacent to both endpoints, and the necessary fraction \(\lambda_{ij}\) of class \(j\). The above class interval gives \(2/5\le\lambda_{ij}\le3/5\) on the whole \(q\)-band. The ten complete costs average at most \(L(q)\), strictly less at unequal class sizes. Each missing compatible edge has average coefficient at least \(2(2/5)/10=2/25\). Each extra edge has average coefficient at most \([4+2(3/5)^2]/10<12/25\) by Cauchy–Schwarz on the two endpoint coefficients. Therefore
\[
       \beta_q(G)\le L(q)-(2/25)M+(12/25)F
                     \le L(q)-(4/425)M .
\]
At equality \(M=F=0\) and the class sizes are equal. The balanced complete five-cycle attains the bound throughout the interval.

The same inequality gives \(M\le(425/4)e,\ F\le(125/8)e\) whenever \(\beta_q\ge L(q)-e,\ e\le1/4000000\); the transport comparison ensures the near-half branch. This vertex-mass neighbourhood is distinct from the [one-sided edge-deletion neighbourhood](Mean-shortfall-local-density.md), which allows missing pairs in the underlying five-cycle subgraph.

[Exact scalar replay](verify_large_complete_core.mjs) · [Output](large-complete-core-replay.json).
