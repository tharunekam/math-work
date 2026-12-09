# Thinning obstruction to switch-orbit and partial-row vacancy repair at unrestricted extremal density

Written mathematics and exact finite integer replay, not a kernel proof. This extends the preceding parity-template orbit obstruction to arbitrary input with many three-edge faces, and conditionally to unrestricted near-extremizers themselves (not exact maxima or saturated inputs).

## Finite simultaneous lower bound

Let H be any square-free subgraph of Q_n, n>=2, with V=2^n. Independently delete each retained edge with probability q in (0,1/2], producing G. For S a set of m>=2 directions, write F_S=m(m-1)V/8 for the number of geometric squares using two directions in S (including all layers), T_S for the number of those squares with exactly three retained H-edges, and p_S for the retained density of H in the rows S. Then

    T_S >= (4 p_S-2) F_S.                                (1)

Indeed the sum of H-occupancies of these squares is (m-1)e_S(H)=4p_S F_S, while every occupancy is at most two except the three-edge faces, which contribute at most one further unit apiece. No positivity assumption is needed in this identity.

For a vertex gauge g:Q_n->{0,1}, switching an edge xy means XOR with g(x)+g(y) modulo two. In an H-three-edge face, its unique initially missing edge has a deterministic switched bit. There is exactly one prescribed deletion pattern on the three retained edges making their switched bits all equal to this fourth bit. Consequently the probability of monochromatism on the face after thinning and switching is

    q^a (1-q)^(3-a) >= q^3,

for some a in {0,1,2,3} determined by the gauge and the face. This is valid for every gauge, not just feasible switches. Each retained H-edge belongs to at most m-1 of the counted S-faces. By the read-k lower tail inequality proved in orbit_vacancy_obstruction.md (apply it with k=m-1), for any d in (0,1),

    Pr[ M_S(g) < (1-d) q^3 T_S ]
       <= exp[-d^2 q^3 T_S / (2(m-1))],                 (2)

where M_S(g) counts monochromatic S-faces (empty or full) in the switched G. It suffices to count the three-edge input faces; all other monochromatic faces can only help. If T_S=0 the lower bound is automatic.

Thus for prescribed m0>=2 and tau>0, except with probability at most

    exp[(V+n) log 2 - d^2 q^3 tau m0 V/16],             (3)

simultaneously for every S with m>=m0 and T_S>=tau F_S and every gauge, M_S(g)>=(1-d)q^3 T_S. The union has at most 2^n choices of S and 2^V gauges. Formula (3) uses F_S/(m-1)=mV/8. The count is over all layers; no claim about a particular fixed layer is needed. A modification that changes arbitrary edges only in directions outside S cannot affect these faces. If its output is square-free, each counted monochromatic square is empty. This applies also when the row modifications and the gauge are chosen after seeing G, or when the gauge is performed after row modifications: a vertex switch acts by XOR and preserves the statement that all differences from the switched G are on rows outside S.

## Conditional cofinal extremizer consequence

Let a_n be the unrestricted maximum normalized edge density in Q_n. Uniform facet averaging makes a_n nonincreasing; let p*=lim a_n. Suppose p*>1/2, write delta=p*-1/2, and let H_n be any square-free sequence with p(H_n)->p*. The conclusion below is conditional only in the sense that positive limiting surplus is hypothesized; its finite inequality above is unconditional.

For each n put k=floor(sqrt(n)) and

    eps_n = |p(H_n)-p*| + (a_k-p*) + 1/sqrt(n).

Then eps_n->0. Uniformly over every S of size m>=1,

    p_S >= p* - n eps_n/m.                             (4)

To see this, split all rows into S and its complement. The density in the complement is the average of restrictions to its coordinate subcubes, so it is at most a_(n-m) if n-m>=1. When n-m>=k, a_(n-m)<=a_k. When n-m<k, bound that complement's contribution to the ambient density by (n-m)/n <=1/sqrt(n) instead; for n-m=0 it is zero. Thus its normalized contribution is at most ((n-m)/n)p*+(a_k-p*)+1/sqrt(n). Subtraction from p(H_n) proves (4).

Take

    m0(n)=max(2,ceil(n sqrt(eps_n)),ceil(sqrt(n))),
    q_n=n^(-1/8),  d_n=n^(-1/32)

for all sufficiently large n (so q_n<=1/2). We have m0=o(n), q_n,d_n->0, and d_n^2 q_n^3 m0 >= n^(1/16)->infinity. By (4) and (1), uniformly for m>=m0,

    p_S>=p*-sqrt(eps_n), T_S >= (4delta-4sqrt(eps_n)) F_S.

For large n the last coefficient is at least 2delta. Apply (3) with tau=2delta. Its failure probability tends to zero, since the negative coefficient of V diverges. Independently, the expected number of deletions is q_n e(H_n); by Markov the probability of more than sqrt(q_n) e(H_n) deletions is at most sqrt(q_n). Thus for each sufficiently large n there exists a thinning G_n, with at most sqrt(q_n) e(H_n) deletions, for which all the simultaneous lower bounds hold. In particular p(G_n)->p*, G_n is square-free and is asymptotically near-extremal.

Every square-free graph obtained from G_n by any vertex gauge and arbitrary edits restricted to the complement of S, where |S|>=m0(n), has at least

    (1-d_n) q_n^3 (4delta-4sqrt(eps_n)) F_S              (5)

empty geometric squares. In particular no covered graph is reachable this way with m0 or more rows left unchanged (after the gauge); exact coverage by switching plus row edits must edit at least n-m0+1=n-o(n) distinct rows. With a fixed retained fraction of directions, the vacancy fraction is bounded below by a positive constant times q_n^3 for each large n. These statements concern worst-case asymptotically near-extremal inputs obtained by a vanishing downward perturbation, not the existence of a good near-extremizer.

## Relevance and limits

The earlier obstruction needed a below-half parity template. Here, if the Erdős conjecture were false, the obstruction would occur even at the unrestricted limiting maximum density, and survive arbitrary changes on all but a sublinear number of rows after a vertex switch. It obstructs an exact-cover algorithm that repairs every asymptotically near-extremal input in its parity orbit or with few row changes. It does not obstruct CofinalSparseWitnesses: the lower bound in (5) tends to zero, the inputs may be unsaturated, the root only asks for existence, and row surgery could edit almost every direction. In particular, this does not prove the conjecture or a fixed-price inequality. Further progress needs a selection principle for exact or suitably optimized extremizers, not a universal small-support repair for arbitrary near-optima.

The replay checks the unique local deletion pattern at every gauge and missing edge, exact rational lower bounds for all tested probabilities, every square-free Q2 and Q3 input and all direction subsets, read multiplicities, exact expected monochromatic counts across all deletion masks and all gauges modulo constants on a deterministic sample of Q3 inputs (including every maximum), and literal invariance of untouched faces under random row surgery in sampled Q4 graphs. The asymptotic simultaneous estimate and choice of parameters are analytic, not established by finite enumeration.
