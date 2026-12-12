# Cluster-sensitive mixed annular refill

2026-12-12. Bounded written research handoff for w57-erdos99-20261205, observed generation 5. Not Lean checked. This combines the prior WEIGHTED-ANNULAR-EXCHANGE.md with conflict matching, but makes the cost depend on the angular union of shallow-site conflicts rather than the number of shallow sites. It supplies a strict shortening certificate, not a claim of the exact root.

## 1. Exact mixed-shell criterion

Let A be a finite one-separated set of n>=2 sites of diameter D. Fix an origin and s with 2s<D. Let B be any subset containing all sites outside the closed disk of radius s, c=|B|, and C=A minus B. Let Q be a k-point one-separated trial shell in that disk, whose rigid rotation through angle t is Q(t). Write G(t) for the bipartite graph with parts C and Q(t), and an edge for distance strictly below one (including coincidences). Then there is a one-separated subset of the mixed configuration with at least n sites if and only if

    nu(G(t)) <= k-c,                                      (1)

where nu is the maximum matching size. Indeed the maximum independent set size of a bipartite graph equals its vertex count minus its minimum vertex cover size, and Konig's theorem equates that cover size with nu. Independent labels cannot coincide because coincidence is a conflict. All mixed sites lie in the radius-s disk. Taking exactly n sites and scaling by the attained minimum distance, if necessary, gives diameter <=2s<D. This proves (1) is sufficient for a strict original-optimizer contradiction; it is necessary only for this particular mixed candidate family, not for arbitrary competitors.

For a fixed Q, the graph is constant on open intervals between finitely many contact angles: for each pair of noncentral sites the squared distance is a constant minus twice the product of their radii times a cosine of a translated angle. Each equation for distance one has at most two solutions modulo 2pi unless the distance is constant. Constant pairs are handled once. Evaluate both open-cell representatives and contact angles themselves; at equality the conflict is absent. Thus the exact finite candidate graph search uses at most 4k|C|+1 graph tests (count endpoints and intervening intervals, with the no-event case included). No numerical phase sampling is needed in principle.

## 2. Angular cluster certificate with two-sided costs

Suppose Q is a union of regular rows: row i has m_i sites of radius v_i with any fixed angular offset. Rows collectively must be one-separated; individual rows need not have the same m_i. For x in C of radius rho_x and direction theta_x, define the open forbidden arc I_i(x) on the angle circle by |v_i exp(i theta)-x|<1. It may be empty or the full circle, with the zero-radius cases interpreted directly. For positive rho_x,v_i and |rho_x-v_i|<1<rho_x+v_i, its half-width is arccos((rho_x^2+v_i^2-1)/(2rho_x v_i)); endpoint conventions do not change arc measure. For x at rho_x+v_i=1 the full circle except a point may occur; the definition of I_i(x) is primary.

Partition C into any finitely many clusters C_j (not necessarily geometrically separated). Set U_ij=union_{x in C_j} I_i(x), measured in radians, and define

    L_j=sum_i m_i |U_ij|/(2pi),
    R_j=sum_{x in C_j} Pr_t[x has any neighbor in Q(t)].

Then every original global optimizer must satisfy

    sum_j min(L_j,R_j) >= k-c+1.                           (2)

In fact, let A_j(t) be the number of nonisolated C_j sites and T_j(t) the number of trial neighbors of C_j. Either delete those A_j(t) core sites or those T_j(t) trial sites: either choice covers every edge incident to C_j. The union of these cluster covers is a cover of the entire conflict graph; overlap between trial-neighbor sets only lowers its size. Thus nu<=sum_j min(A_j,T_j). Uniform rotation gives E A_j=R_j and E T_j=L_j by finite linearity (each of the m_i trial angles is uniform). Therefore E nu<=sum_j min(L_j,R_j). If this bound is strictly below k-c+1, integrality forces some phase with nu<=k-c, giving (1). No independence of conflicts or phases between rows is assumed.

For each cluster use either union length or the old per-site expected deletion cost; a singleton recovers the latter or improves it. Taking one cluster permits discarding all intersecting trial sites instead of all intersecting original sites. Partitioning permits both choices within the same phase. All the arc lengths and hit probabilities are finite circle-union calculations, including wrapping arcs and equal endpoints. With no clusters the sum is zero.

## 3. Explicit asymptotic family strictly improving the earlier weighted test

Let m tend to infinity through odd integers, R=1/(2 sin(pi/m)). The original shell is the regular unit-side m-gon of radius R, realizing D=2R cos(pi/(2m)). Add a cluster C of q=floor(0.21 m) sites at radius rho=R-1.2 with successive angular spacing 1.01/R (no wrap). All original distances are >=1 for sufficiently large m: the original shell has minimum one, the radial gap from shell to cluster is 1.2, and the minimum cluster chord tends to 1.01; total cluster angular span tends to 2pi*0.21*1.01<pi, so minimum chord occurs consecutively. All sites lie in the radius-R disk. The largest possible cross or core distance is at most 2R-1.2<D for large m; hence the shell indeed realizes the full diameter. This is not claimed to be an optimizer.

Delete the m old shell sites. Use a zigzag trial shell alternating radii s=R-1/R and r=R-0.5, with l=floor(1.14*pi*R) sites on each radius and angular spacing pi/l between consecutive trials. Its cardinality k=2l has k/m ->1.14. For consecutive trials the squared separation tends to 0.25+(1/1.14)^2>1. For nonconsecutive trials the smaller angular distance is at least 2pi/l, giving distance >=2r sin(pi/l) ->2/1.14>1. Thus Q is one-separated for large m. Also 2s<D: R^2(1-cos(pi/(2m))) tends to 1/32<1, using R/m ->1/(2pi). All C sites lie in radius s.

The outer trial row cannot conflict with C since s-rho=1.2-1/R>1. The inner row's forbidden arc for each x has half-width alpha=2 arcsin(sqrt(1-0.7^2)/(2 sqrt(rho*r))). Consequently R alpha ->sqrt(0.51). For a single x the hit probability is min(1,l alpha/pi) ->1.14 sqrt(0.51), which is about 0.814. The old weighted criterion for deleting every conflicting original requires sum_x Pr(hit)<=k-m. But the ratio of that sum to m tends to 0.21*1.14*sqrt(0.51)>0.14, whereas (k-m)/m ->0.14. Hence that sufficient criterion fails.

On the other hand the union of forbidden arcs for the single cluster is contained in an angular arc of length (q-1)*1.01/R+2alpha. At every phase the number of inner trial sites in that arc is at most l*((q-1)*1.01/R+2alpha)/(2pi)+1. Dividing by m, this upper bound tends to 0.57*0.21*1.01=0.120897<0.14. Thus for every phase, discarding the conflicting trial sites and keeping the entire old cluster leaves at least m trials for sufficiently large m. Select m trials and retain the cluster. The resulting n-point one-separated configuration has diameter <=2s<D. This demonstrates a genuine strict gain in the certificate (even the uniform-in-phase version), not just a difference between abstract graph bounds. It does not say that the old deletion strategy itself fails in every phase, only that its expectation test does not certify this family.

One can add arbitrary one-separated deep-core sites in radius R-2.3 without changing any cluster or trial conflict counts, since their radial gaps from the cluster and both trial radii exceed one for large R. Thus the example need not be sparse in its interior.

## 4. Next exact obligation

For an actual optimizer admitting such an outer shell, every cluster partition must obey (2), constraining angular concentration of the shallow sites in addition to their radial counts. In the two-row case a useful sufficient certificate is to find clusters whose union-of-forbidden-arcs cost plus the cost of the remaining diffuse sites is less than the integer trial surplus plus one. The existing almost-unit triangle matching alone does not imply this, nor has unrestricted original geometry been shown to admit a sufficiently circular shell. The exact universal root remains open; no claim of native acceptance is made for these results.
