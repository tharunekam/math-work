# Vacancy-line localization for ultrathin triangular-lattice replacements

2026-12-12 UTC. Bounded written mathematical handoff, w57-erdos99-20261205, observed generation 5. No Lean acceptance claimed. This strengthens the integer component gain in PERIODIC-EDGE-ENERGY / weighted separator work in the ultrathin label regime. It does not require a positive lower bound on any nonzero original edge gap.

## 1. Exact finite replacement and line estimate

Let Lambda be a unit triangular lattice with unit directions e1,e2,e3=e2-e1, where e1 and e2 meet at 60 degrees. Let S be a finite one-separated set admitting an injective labeling p_lambda=lambda+u_lambda by a set J of lattice sites, with M=max |u_lambda|<1/2. Let N={lambda in Lambda: dist(lambda,S)<1}. Then J is contained in N. Define V=N minus J and g=|V|=|N|-|S|. The infinite packing P=(Lambda minus N) union S is one-separated, has occupied labels Lambda minus V, and displacement u=0 on all occupied labels outside J. These facts use strict conflict distance, including coincidence. All nonzero displacements have finite support.

Let L>=1 bound the number of nonzero displacements on any line parallel to any of the three unit directions (for example |S| is always sufficient, or floor(diam J)+1 when J is nonempty). Call a lattice line clean if it contains no vacancy from V. For a clean line in direction e, write consecutive displacements u_k and a_k=e dot u_k, with finite support. Separation gives

    2(a_{k+1}-a_k)+|u_{k+1}-u_k|^2 >= 0.

The sum of the a increments is zero, so total positive and total negative variation coincide. Each negative increment has magnitude at most |u_{k+1}-u_k|^2/2. Since a_k vanishes at both ends, its absolute value is bounded by total negative variation. Hence at every label on the line

    |e dot u_lambda| <= (1/2) sum_k |u_{k+1}-u_k|^2
                        <= 2 sum_k |u_k|^2 <= 2 L M^2.       (1)

The middle inequality uses |v-w|^2<=2|v|^2+2|w|^2; each vertex is incident to two line edges. All sums have finite support.

Call an occupied label bad if at least two of its three lines contain a vacancy; otherwise call it good. For any two distinct lattice directions e,f, |v|<=2 max(|e dot v|,|f dot v|): the acute angle between the unoriented axes is 60 degrees, and the minimum over unit v of the maximum absolute projection is sin(30 degrees)=1/2. Thus

    |u_lambda| <= 4 L M^2 at every good occupied label.       (2)

If r_i is the number of lines in direction i meeting V, each r_i<=g, and each pair of line families has r_i r_j intersections (all lattice sites for these primitive directions). Every vacancy belongs to each pairwise intersection set. Taking the union and excluding vacancies gives

    #bad <= sum_{i<j}(r_i r_j - g) <= 3g(g-1).                (3)

In particular if g=0 or 1 all occupied labels are good. If M>0 and 4LM<1, (2) at a maximally displaced label is impossible. Therefore every genuinely displaced cluster with ultrathin labeling (4LM<1) has replacement gain at least TWO, not merely the strict Hall gain of one.

More generally the number of original labels with |u_lambda|>4LM^2 is at most 3g(g-1). There is also a mass estimate. On good labels |u|<=2 times the sum of absolute projections on their clean lines. Sum (1) over the nonzero sites of each clean line (at most L), then over all three directions, to obtain

    sum_good |u| <= 12 L sum_all |u|^2 <= 12 L M sum_all |u|. (4)

Here both sums over all labels are over finite nonzero displacement support. If 24LM<=1 and M>0, at least half of total displacement mass is on bad labels; hence

    sum_all |u| <= 6 M g(g-1).

This is useful even for arbitrarily small absolute strain: if a positive fraction of m labels have displacement >= c M, where c>0, then g is at least of order sqrt(m) when 24LM<=1. No such coherence of original optimizer labels has been proved.

## 2. Sharp two-vacancy example and infinitesimal version

The lower bound two is sharp. Let J={0}, p=t(e1+e2) with 0<t<1/10. Its own label and the two unit lattice neighbors e1,e2 are at distance <1. The other four unit lattice neighbors have nonpositive dot product with e1+e2, hence their squared distances to p are >=1. Every nonunit lattice neighbor is at distance >=sqrt(3)-sqrt(3)t>1. Thus N={0,e1,e2}, g=2. The full mixed packing has just two vacancies and one displaced site. In particular no universal gain of three follows from tiny displacements alone.

For a differentiable feasible family with fixed vacancy set and fixed finite support, based at u=0, the velocity v satisfies e dot (v_{k+1}-v_k)>=0 along every clean line by differentiation of the one-sided squared separation inequality at t=0 from t>=0. Finite support forces e dot v=0 along that line. Thus all velocities vanish outside the at most 3g(g-1) bad sites. This linear localization is independent of support diameter, while the finite nonlinear estimate uses L. It does not claim that zero derivative implies no finite motion; the small finite rigidity for g<=1 follows instead from (2).

## 3. Quantitative matching consequence

Suppose an original pair p_lambda,p_mu in S has distance in [1,1+delta] and 1+delta+2M<sqrt(3). Their labels are distinct and at distance <sqrt(3), so their label distance is exactly one. When both labels are good, the triangle inequality and (2) give

    0 <= |p_lambda-p_mu|-1 <= 8 L M^2.                       (5)

A vertex-disjoint matching of original pairs of length <=1+delta with length excess strictly greater than 8LM^2 has size <=3g(g-1), since each such edge uses a different bad endpoint. Likewise, a family of t disjoint almost-unit triangles loses at most 3g(g-1) triangles when one discards those with a bad endpoint; all remaining original sides satisfy (5). If each remaining squared distance is rational with positive denominator <=Q and

    Q*(16 L M^2 +64 L^2 M^4)<1,

then all these remaining squared distances are exactly 1: a nonunit rational >=1 of denominator <=Q differs from 1 by at least 1/Q. In particular t>3g(g-1) forces an exact ORIGINAL triangle under these additional hypotheses. This is a conditional sharpening of the arithmetic approach, not a bound on denominators inferred from optimality. The existing n/19 nonunit matching guarantees strictly positive gaps, not gaps bounded below by 8LM^2.

## 4. True-optimality use: integer gain in a diameter-cover replacement

Let A be an original global diameter minimizer of n>=2 sites, K=conv A, and T a vertex cover of the graph of original diameter pairs. Let C=A minus T. Take disjoint nonempty subsets S_j of C such that their full lattice conflict neighborhoods N_j are pairwise disjoint, contained in int K, and have no distance-<1 conflict with C minus union S_j. (For example take interior components of the full conflict graph on C and lattice neighbors.) Each S_j may have a different local label bound M_j,L_j, but the replacement neighborhoods here are in the same unit triangular lattice. Write g_j=|N_j|-|S_j|.

Replace all S_j by N_j, retaining the rest of C. The result is one-separated and contains n-|T|+sum g_j sites. No original diameter pair survives because T covers them; every distance involving a new interior site is <D since a point in int K can be extended a little along the ray from any other point of K, while diam K=D. Thus if sum g_j>=|T| one obtains a strict shortening competitor by retaining exactly n sites (and normalizing attained minimum separation if required). Consequently

    sum_j g_j <= |T|-1.                                      (6)

For each ultrathin labeled component with M_j>0 and 4L_j M_j<1, its contribution is at least two. For components with a known number a_j of strongly displaced labels, (3) further gives g_j>=ceil((1+sqrt(1+4a_j/3))/2) when a_j>0. Combining any valid such lower bounds in (6) improves the earlier one-slot-per-confined-component necessary inequality. For example at most floor((|T|-1)/2) ultrathin genuinely displaced interior components can coexist. This uses genuine original optimality, not local saturation. It is independent of the magnitude of the nonzero displacements, provided the ultrathin hypothesis holds.

## 5. Scope

The full-lattice labeling of earlier Hall results only gives errors <1, not 4LM<1; bulk charts have variable orientation and finite accuracy, and do not supply these hypotheses. Dense almost-unit triangles may lie in one large component. No contradiction for unrestricted optimizers follows yet. The new line estimates isolate a concrete route: find many separated confined clusters with compatible ultrathin lattice labels, or show strong displacement mass must consume too many vacancy slots in the global diameter-cover budget. No change to the exact root, no Lean build or formal submission claimed.
