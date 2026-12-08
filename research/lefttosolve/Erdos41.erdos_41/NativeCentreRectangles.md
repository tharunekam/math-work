# Native-centre rectangles in a logarithmic band of earlier cohorts

## Scope and distinction

This extends TensorOverlapEarlierCohorts.md and InverseAgeNativeStencil.md. The prior common centres could be arbitrary integers and unrelated across cohorts. Here the entire centre stencil is an exact translate of the SAME set of actual external sites, for every cohort; both the later driver and external centre sites are shared across all cohorts. Old anchor assignments can be made completely disjoint. It is a necessary condition for a bounded-cubic parent, not a proof or disproof of the root.

## 1. A finite rectangular extraction theorem

Let A be an ordinary integer B_h set, h>=2. Let P, Q, E_1,...,E_k be mutually disjoint subsets, with |P|=s, |Q|=v, |E_j|=m_j. For each E_j, take its distinct-site h-sum labels. After removing at most half of each E_j, assume the remaining labels have at least L_j elements; e.g. take L_j=binom(floor(m_j/2),h), when positive. Put

    W_j = diam(P)+diam(Q)+h diam(E_j)+1,
    delta_j=L_j/W_j, Delta=product(delta_j).

All the assertions also apply to hereditary marked families with the stated lower bounds after those erasures. Fix integer t>=2 and R>=1 satisfying

    s R <= min_j m_j/(2h),
    s R <= t v/2,
    2 R (1+h k t(t-1)) <= (v/2) Delta^t.                  (1)

Then all but fewer than 2t^2/Delta of the drivers can be partitioned into t-element groups G. For every such group there is an R-element set Q_G in Q and integers z_{G,j} such that, for every p in G and q in Q_G,

    p + sum(U_{G,j,p,q}) = z_{G,j} + q,                  (2)

where U is an h-element subset of E_j. The Q_G are pairwise disjoint. ALL old anchor sets U in a given cohort, across every group, driver and external centre, can be chosen mutually disjoint. Different cohorts already have disjoint anchors. In particular the actual centre gaps q-q' are native gaps of the parent, identical across every prescribed cohort of a group. This is stronger than mere coherent but unrelated integer centres.

Proof. Greedily work with r remaining drivers, v' remaining external sites and the unused old cohorts. Before a new group, (1) guarantees v'>=v/2 and at least half of every old cohort remains. For each j independently choose a uniform integer shift in the inclusive interval

    [min(P)+h min(E_j)-max(Q), max(P)+h max(E_j)-min(Q)].

The interval has W_j positions. For a fixed pair (p,q), the values p+sum(U)-q, over the surviving distinct labels in E_j, are all different and lie in that interval. Thus the probability of (2) in every coordinate is at least Delta. There exists one vector of shifts giving at least Delta r v' edges in the bipartite graph of jointly eligible pairs.

Suppose r>=2t^2/Delta. For q let d_q be its degree. The number of ordered distinct t-tuples of drivers adjacent to q is (d_q)_t. Jensen applied to (x-t+1)_+^t, and the integer inequality (d)_t >= (d-t+1)_+^t, give

    sum_q (d_q)_t >= v' (r Delta-t+1)^t
                   >= v' r^t Delta^t/2.

The last step uses (1-(t-1)/(r Delta))^t >= 1-t(t-1)/(r Delta) >= 1/2. Dividing by at most r^t distinct ordered tuples gives one t-group with at least v' Delta^t/2 common external neighbours. The same shifts work for every cell of this rectangle, in every cohort.

The following cancellation facts use actual B_h, not merely independent label capacity.

* For fixed q, old words at different drivers p,p' are disjoint: cancellation of any common anchor in p+U=p'+U' would give equal h-sums with different driver sites.
* For fixed p, old words at different q,q' are disjoint: if U,U' share an anchor, (2) gives equal h-sums consisting of the remaining h-1 old anchors and q' or q, contradicting disjoint roles.
* For differing p,p' and q,q', the old words intersect in at most one site. Two common anchors could be cancelled from p+U+q'=p'+U'+q, leaving equal h-sums with different external sites.

The first two facts imply that any old site occurs in at most t distinct cells of this rectangle in a given cohort, and never twice at one external centre. The graph on common external neighbours that joins two centres when their old words reuse an anchor in ANY cohort has maximum degree <= h k t(t-1). A greedy independent set has size at least the number of vertices divided by 1+h k t(t-1). By (1) and v'>=v/2, at least R centres survive. Select R of them. Remove the group, these R actual external sites, and their h t R anchors per cohort before the next step. These selections preserve (1)'s half-erasure bounds because there are at most s/t groups in total. The process stops only when r<2t^2/Delta. This proves the claim, including all simultaneous disjointness.

## 2. Consequence for the unrestricted cubic question

Assume a hypothetical infinite increasing B_h row with a_n<=D n^h at every positive rank. Fix 1-1/h<beta<gamma<1, e=h beta-h+1>0, g=beta-e>0. In ranks [N,2N) choose s= floor(c_D N^e) actual drivers in a physical interval of length ceil(N^(h beta)), by pigeonholing that rank block into intervals of this length. Choose the external set Q to be ranks [floor(N^beta/2), floor(N^beta)), and choose all prescribed disjoint dyadic cohorts E_j with lower rank m in [ceil(N^beta), N^gamma]. Thus v and min m_j are asymptotic to constants times N^beta, all sets are disjoint for large N, and each W_j=O_(D,h)(m_j^h). Even after half erasure each L_j is bounded below by a constant times m_j^h. Hence delta_j>=delta>0 uniformly, with delta depending only on D,h.

Take any growing or fixed t>=2 and k>=1 with tk<=c log N, with c>0 small enough that c log(1/delta)<min(e,g)/8. Then Delta^t>=N^(-min(e,g)/8), and t,k=O(log N). The unmatched bound 2t^2/Delta is o(s). With R=floor(N^(g/2)), all of (1) hold for sufficiently large N: sR=O(N^(beta-g/2))=o(N^beta), and R(1+hkt(t-1))=O(N^(g/2)log^3 N)=o(N^(beta-min(e,g)/8)), since 0<g<beta. For fixed t choose gamma-beta small enough to include every dyadic cohort in this full logarithmic band. For fixed k one may instead take t proportional to log N.

Therefore nearly all drivers belong to t-groups, each with polynomially many actual external sites from the SAME earlier rank block. The translated external stencil appears in every cohort's common centre set. All old anchors are distinct within a cohort even across different groups and different external centres, and each external site belongs to just one group. The conclusion remains valid after fixed positive-fraction erasures before the procedure, provided surviving cohort sizes and driver counts retain their stated orders. The original unbounded-price question is not settled; equations (2) contain h+1 sites on the left, and their right-hand shifts are not necessarily actual site sums.

## 3. Why alignment alone is insufficient: an exact arbitrary finite rectangular model

For h=3, choose any finite t,r,k>=1. In a free abelian group choose independent basis elements p_i,q_l,z_j, u_{j,c}, and v_{j,i,l}. Here c=c(i,l) is a Latin rectangle colour: no two cells in one row or one column have the same c. For each cell define

    w_{j,i,l}=z_j+q_l-p_i-u_{j,c(i,l)}-v_{j,i,l}.

The actual sites are the p_i,q_l,u's,v's,w's; the z_j are auxiliary, NOT sites. The three anchors u,v,w obey (2). One may use unique c per cell for fully disjoint anchors, or c=i+l modulo max(t,r) for genuine diagonal old-site reuse. Old cohorts are disjoint.

The actual sites form a B3 set. Cancel common sites in any equal triple relation. The independent coordinate v_{j,i,l} implies that each nonzero signed w multiplicity must be accompanied by exactly the same signed multiplicity of its private v site. Thus each side has at most one unmatched w, and the z_j coordinates force one on each side in the same cohort if there is any at all. The two remaining site slots (one per side) are the only places that can cancel the residual vector

    q_l-q_l' - p_i+p_i' - u_{j,c(i,l)}+u_{j,c(i',l')}.

All remaining sites are basis elements: no other w or private v can occur without a new unmatched pair. If both i and l differ, the residual already has four distinct external coordinates; two signed basis terms cannot cancel them. If just one index differs, Latin colouring gives distinct u coordinates in addition to the two external coordinates, again impossible. If neither differs the unmatched w's were identical, contrary to cancellation. With no unmatched w, the remaining site vectors are independent basis elements and the relation is trivial. This proves B3, including repeated summands.

Map the group into integers by sending its ordered basis to successive powers of 16. Every coordinate of a difference of two triple sums has magnitude at most 6, so a nonzero vector of that kind cannot map to zero: the highest nonzero digit dominates the absolute sum of lower digits. Translate all sites by a common positive integer if needed. The relation (2) persists, with z_j adjusted by three times that translation. If ordered blocks are desired, translate each of P,Q,E_1,...,E_k by separate multiples of a large scale times distinct powers of 4. The scale exceeds the entire old triple-sum span; equality of triples then forces the same block counts by uniqueness of base-4 digits, followed by old B3. Each z_j absorbs the corresponding block shifts. Thus arbitrary finite aligned native-centre rectangles, even with prescribed diagonal anchor reuse, occur in genuine integer B3 sets. This construction has no uniform cubic density, so it is a limitation on finite stencil arguments only.

## Verification boundary

The companion exact regression independently checks the finite averaging/degree bound, falling-factorial comparisons, the cancellation incidence constraints, and actual integer B3 rectangular models with both disjoint and reused anchors. It does not certify the asymptotic root or provide a pinned Lean kernel receipt. The new discrete structure to attack is the repeated *native* centre differences across all cohorts, rather than unrelated common centre labels. Any future contradiction must use their all-rank abundance or interaction with further site identities; mere existence of an arbitrary finite aligned rectangle cannot suffice.
