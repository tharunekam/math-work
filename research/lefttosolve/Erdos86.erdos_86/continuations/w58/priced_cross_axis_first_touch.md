# First-touch deletion budget for changing-axis vacancy-price trajectories

Written mathematics with independent finite integer replay. No unrestricted density theorem is claimed.

## Setup and exact restriction inequality

Let n>=3, K=2^(n-1), E=nK, and let Z(G) count geometric empty squares. Fix lambda>=0, mu=4 lambda/(n-1), and raw score Phi(G)=e(G)-mu Z(G). Denote the normalized maximum by V_n(lambda)=max Phi/E. Consider any trajectory of square-free graphs starting at G. At each step designate an axis (possibly already designated); additions are allowed only in that axis, while deletions in other axes are unrestricted. Literal horizontal repairs are a special case. For each axis j, let H_j be the graph immediately before its first designation, or the final graph if never designated. Let S_j consist of axes designated strictly before this stopping time. No edge in a direction outside S_j has been added from G to H_j. Define

    d_j = e_j(G)-e_j(H_j) >= 0,
    Delta_j = e(H_j)-e(G),
    Gamma_j = Phi(H_j)-Phi(G),
    z_j = Z_j(G) = number of empty squares involving j in G,
    c_j = number of initial empty squares with axis pair {j,k}, k in S_j.

Write delta_j for the sum of the raw priced deficits of the two initial j-facets, with the SAME normalized price lambda in dimension n-1, hence raw price mu'=4 lambda/(n-2). More explicitly,

    delta_j = 2 max Phi_(n-1) - [e(G)-e_j(G)-mu'(Z(G)-z_j)] >= 0.

Here Phi_(n-1) uses mu'. Let DeltaZ_j=Z_j(H_j)-Z_j(G), where Z_j counts empty squares involving j. Every initial empty square using j and k outside S_j stays empty (all four edges are in undeclared directions). Hence DeltaZ_j >= -c_j.

The total raw score gain of the two j-facets between G and H_j is exactly

    Gain_j = (n-1)/(n-2) Gamma_j + d_j - Delta_j/(n-2) + mu' DeltaZ_j.    (1)

Indeed this gain is Delta_j+d_j-mu'[(Z(H_j)-Z(G))-DeltaZ_j], and (n-2)mu'=(n-1)mu. This derivation does not divide by lambda and holds at zero price. The two resulting facets are square-free, so Gain_j<=delta_j. Thus

    d_j <= delta_j + [Delta_j-(n-1)Gamma_j+4 lambda c_j]/(n-2).          (2)

Importantly this uses the INITIAL facet deficit, not an assumption that the subsequently repaired axis is good in the output network. It applies through arbitrary cross-axis changes, without a common matching support or a choice of deletion phase.

## Summing across the first-designation order

Every edge contributes to exactly n-1 pairs of coordinate facets; every square contributes to n-2. Consequently

    sum_j delta_j = (n-1) E [V_(n-1)(lambda)-Phi(G)/E].                 (3)

Every initial empty square is counted in at most one c_j: only the endpoint designated later can count the earlier endpoint. For a full first-designation order, equality holds; if both directions are never designated, neither counts it. Since no additions are allowed in a direction prior to its first designation, d_j counts ALL horizontal deletions in that direction before it is ever designated (including deletions in never-designated directions). Define D_pre=sum_j d_j. Summing (2) gives the exact uniform upper bound

    D_pre <= sum_j delta_j
             + [sum_j Delta_j-(n-1)sum_j Gamma_j+4 lambda Z(G)]/(n-2). (4)

No factor proportional to the number of earlier repairs multiplies the initial vacancy count. Individual bounds (2) also apply to any subset of the stopping times, including a prescribed set of good axes. A repeated designation does not restart the budget for that direction.

## Cofinal exact priced maxima, and uniformly absolute-near-optimal prefixes

Suppose G is an exact priced maximum. Put a_n=(n-1)(V_(n-1)-V_n). Facet monotonicity and the existing cofinal gap lemma give unbounded n with a_n->0. At zero price, every neutral trajectory has Delta_j=Gamma_j=0, and (4) gives D_pre/E<=a_n. This is uniform over every order, all intermediate graphs, and even arbitrarily many repeated designations. It controls every horizontal deletion before the first visit to its own row, not merely the deletions in the first step.

For lambda>0, allow all prefixes to have raw deficit at most epsilon_n K from the exact maximum, with epsilon_n->0. Then Gamma_j>=-epsilon_n K. Let omega_n be the range of edge densities among all such absolute-near-optimal graphs (including G). In particular Delta_j<=E omega_n. Dividing (4) by E gives

    D_pre/E <= a_n + n/(n-2) omega_n
                   + (n-1)/(n-2) epsilon_n
                   + lambda (n-1)/(n-2) v(G),                        (5)

where v(G)=Z(G)/(n(n-1)K/4). At every differentiability point of the limiting convex function V(lambda), omega_n->0 and v(G)->v_lambda=-V'(lambda), uniformly, by the exposed-face squeeze in priced_cofinal_blocks.md. Thus cofinally

    limsup D_pre/E <= lambda v_lambda.

In fact the row contraction law applied to a limiting optimizer gives p_lambda-1/2>=2 lambda v_lambda (the left derivative at t=1 of t(p_lambda-1/2)-lambda t^2 v_lambda is nonnegative). Therefore lambda v_lambda<=V(lambda)-1/2<=1/(16 lambda), by signed_square_prices.md and v>=s. This is a budget at the scale of the priced surplus, and it tends to zero as the fixed differentiability price is taken large. No assumption that a trajectory making coverage progress exists has been used.

The remaining debt is real: deletions on an axis AFTER its first designation can be repeatedly funded by new edges on later axes. Inequality (4) does not bound that recycled mass, the cost of hard-coverage row changes, or cumulative score losses of nonneutral prefixes. In particular it is not an unrestricted vacancy-price bound or a proof of CofinalSparseWitnesses. A natural next target is to bound recycled mass for an order with actual coverage progress, or construct a near-neutral sweep with a controlled cumulative prefix deficit.

## Exact replay and scope

The companion replay exhausts the 15 square-free Q2 and 2,902 Q3 graphs, constructs all eight labelled Q4 maxima by the facet maximum argument, and samples 96 additional Q4 graphs (104 total distinct). It checks all direction orders on those inputs, with five rational prices, deterministic literal trajectories and chosen neutral trajectories. For Q3 it enumerates every mask and deletion label at each chosen neutral step; for Q4 maxima it tries all masks with one deterministic label, and for other Q4 samples it uses the old mask and two parity masks. It independently checks literal square exclusion, persistence of initial untreated-pair vacancies, exact restriction gain, facet maximum cap, physical first-touch deletion count and aggregate inequality. It is not exhaustive over all trajectories or Q4 graphs. All 1,200 sampled neutral global-optimum trajectories have zero first-touch deletion mass; the general neutral positive-deletion tests concern non-global inputs.

Pinned replay 48560173162 passed with 622,200 prefix checks, 199,080 aggregate checks, 199,080 physical deletion checks, and 6,522,378 neutral candidates. There were 58,650 neutral prefix checks with positive first-touch deletion and 81,220 positive vacancy charge checks. The actual output is archived, byte-matched against expected output, with runner hashes recorded; no new kernel theorem is claimed.
