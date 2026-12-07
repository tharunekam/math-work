# Disjoint type pools and directed two-multiplicity extensions

Independent extension of minimum-type-split.md. This is a constructive lower bound, not a kernel-verified solution of the root. It replaces the matching by higher-degree graphs or by directed graphs for unequal multiplicities.

Write e(n,r,k) for Hypergraph.cliqueExtremalNumber n r k and d(k,r) for its already-known limiting normalized density. Fix k>r>=4, n>=r, a,b>=2, a+b=r. For s=a,b put p_s=r-s, q_s=k-s-1, m=n-1=q_s h_s+c_s with 0<=c_s<q_s. Let P_s be the elementary symmetric polynomial E_{p_s} of the balanced q_s-vector with c_s entries h_s+1 and q_s-c_s entries h_s. For all other s between 2 and r-2 use B_s=e(m,r-s,k-s); put B_s=P_s for s=a,b.

## Several split partners at one source without any loss

Fix a source colour i and multiplicity s. For each of D distinguished other colours allocate a disjoint pool of L>=p_s types; each pool consists of one originally large type and L-1 originally small types of a balanced assignment of the m other colours. This is possible exactly under the resource inequalities

    D <= c_s,     D*(L-1) <= q_s-c_s.

These inequalities are for this particular disjoint-pool method, not universal necessary conditions for every possible physical link. Choose the distinguished partner colour from the h_s+1 colours of the corresponding large type. Remove it from the ordinary assignment and keep all other colours assigned to their original types. Thus each pool has h_s ordinary colours of every type, and its partner can be placed in ANY one of those types without changing the sorted balanced size vector. Split that partner's t clones equally among the pool's L types; take t a positive multiple of L.

A companion set is a p_s-set of physical vertices whose original colours are distinct and whose physical types are distinct. Its exact count is P_s*t^p_s, even when D>1. Here is a useful proof that handles simultaneous choices without a multinomial expansion. Choose one clone independently and uniformly from EACH of the m other colours, then use its physical type to colour the entire m-colour base. For every outcome, each disjoint pool still contains h_s colours in all its types except for exactly one type of size h_s+1. The total type-size multiset is unchanged, so precisely P_s p_s-subsets of the m colours are type-injective. Double count pairs (complete clone choice, type-injective p_s-subset). There are P_s*t^m pairs. Each admissible physical companion set occurs in exactly t^(m-p_s) pairs (choose clones arbitrarily for the colours outside its support), so the claimed count follows. This also proves exact invariance if the split clone populations are unequal; equal populations merely maximize our chosen two-repeat contribution within a pool of fixed size.

Every p_s-subset of the clone block of any distinguished partner that is type-injective is also an admissible physical link edge, even though its base colours are not distinct. We use these only for the two-repeat edges. Their number is choose(L,p_s)*(t/L)^p_s, because one selects p_s distinct pool types and one clone from each. The full physical type link on q_s types is (k-s)-clique-free, as q_s=k-s-1 and p_s>=2.

## Equal multiplicities, even rank r=2a

Use any simple graph G on the n base colours of maximum degree <=D, with L>=a and D satisfying the resource inequalities for s=a. In the link of each colour i take its neighbours as distinguished partners, with one disjoint L-type pool for each. The pool sizes of unused colours can be completed to the same balanced vector; the single-repeat count is always exactly P_a*t^a. For every unordered edge ij of G add all physical edges with a vertices from each endpoint, distinct in the other endpoint's type pool. The count per graph edge is exactly choose(L,a)^2*(t/L)^r.

The all-distinct and internal contributions and all other single-repeat contributions remain unchanged. All counted edge classes are disjoint. The full-fibre clique proof of matched-split-multiplicities.md is unaffected: fixing a repeated colour i and all s of its vertices in a hypothetical k-clique forces every p_s-subset of the remainder to lie in its physical link. For a designated type link the remainder would use k-s distinct types although there are only q_s; for an ordinary link it projects to a forbidden clique. The fact that a source has multiple possible partners does not affect this implication. More formally this is the general physical family from FleetHelpers.PhysicalMultiplicityLink, with one orientation per unordered edge as required by PhysicalPairCount. That family may contain additional edges; only the counted subfamily is used here.

Consequently

    e(nt,r,k) >= t^r e(n,r,k)+n e(t,r,k)
      + n sum_{s=2}^{r-2} choose(t,s)t^(r-s) B_s
      + |G| choose(L,a)^2 (t/L)^r.

Let t go to infinity along multiples of L. Using the preexisting limit theorem, not a new density evaluation, yields

    (n^r-n)d(k,r) >= r! e(n,r,k)
      + n sum_{s=2}^{r-2} (r!/s!) B_s
      + |G| r! [choose(L,a)/L^a]^2.

For an even D<=n-1 a D-regular graph exists by cyclic offsets +/-1,...,+/-(D/2), and for odd D with even n use the even D-1 construction plus antipodal edges. One may always simply choose a smaller admissible degree or a graph of maximum degree D.

## Unequal multiplicities, a != b (including odd ranks)

Here the links for s=a and s=b at a single source are independent. Choose an oriented simple graph J with outdegree bounded by D_a and indegree bounded by D_b. In each source's a-link designate its outgoing neighbours, with pool size L_a>=b. In each destination's b-link designate its incoming neighbours, with pool size L_b>=a. Use independent balanced assignments at the two multiplicities. The resources are D_s<=c_s and D_s*(L_s-1)<=q_s-c_s, s=a,b. If t is divisible by both pool sizes, add for each arc i->j the edge pattern a at i, b at j, type-injective in the corresponding opposite pools.

All other counts and clique-freeness are as above. Taking limits gives

    (n^r-n)d(k,r) >= r! e(n,r,k)
      + n sum_{s=2}^{r-2} (r!/s!) B_s
      + |J| r! choose(L_b,a) choose(L_a,b)/(L_b^a L_a^b).

For any d<=min(D_a,D_b,floor((n-1)/2)), the directed cyclic offsets 1,...,d give n*d distinct arcs without opposite arcs. Even d=1 doubles the number of available pairs asymptotically compared with the earlier matching, without reducing either ordinary link contribution. Opposite arcs could in fact be counted separately when a!=b, but the stated orientation restriction avoids needing an extension of the present Lean pair encoding.

## Rank-four strict improvement over the single-pool matching

Take k=9,r=4,n=9. Here q=6, m=8=6*1+2, so D=2,L=3 are feasible. Use the nine-cycle. B_2=T_6(8)=26, the exact graph extremal number, and e(9,4,9)=125 (all 126 edges except one). The inequality becomes

    (9^4-9)d(9,4) >= 24*125+12*9*26+6*9*(2/3)^2
                   = 5832.

Thus d(9,4)>=81/91. The previous minimum-type matching with l=5 and four pairs has bonus 6*4*(4/5)^2=384/25, strictly less than the new bonus 24. This is a comparison at the same base size, not a claim about the best known bound.

For unequal multiplicities take k=6,r=5,a=2,b=3,n=8. Then q_a=3,q_b=2, m=7, and a directed eight-cycle is feasible with L_a=3,L_b=2. Both ordinary counts are 12 (balanced 3-partite triples and balanced bipartite pairs). The new two-repeat bonus is 8*120/(3^3*2^2)=80/9, whereas the prior four-pair matching gives 40/9. No exact five-uniform limiting value is asserted.

## Formalization and scope

The next local lemma is the exact cardinality of a type-transversal family in terms of the product of the physical type-fibre cardinalities. This avoids assuming every type has the same number of clones, and supplies the pair-side counting input for PhysicalPairCount. The complete-choice double count above is the remaining single-repeat preservation bridge. Neither a finite counting proof nor any regression of it is an official kernel verdict. The tetrahedron case r=3 and the root remain open. No foreground signed, weighted, or apex-recurrence work is changed.
