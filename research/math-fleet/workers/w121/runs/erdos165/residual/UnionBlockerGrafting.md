# Union-deficit grafts and simultaneous avoidance of strongest independent blockers

Auxiliary deterministic result for the unfinished Erdős 165 root. It builds on W121's RankExtremalGrafting.md (generation 7), which used a sufficient single-blocker profile. The exact rank decomposition from that note is used below to prove joint avoidance constraints, including overlapping blockers. No claim of a new Ramsey coefficient, priority over the literature, or a complete prize solution.

## Exact union capacity

Let H be triangle-free, n=|H|, a=alpha(H), Z any puncture of order z, G=H-Z, and M(a)=R(3,a+1)-1. Write b=M(a)-|G|=z+M(a)-n, the number of available new vertices under the true rank-a order envelope. Assume all neighborhoods below lie in G and are independent. For a union U of neighborhoods write d(U)=a-alpha(G-U). This is monotone in U and is between 0 and a.

For neighborhoods A_1,...,A_q and nonnegative integral multiplicities m_1,...,m_q, attach m_i mutually nonadjacent gadget vertices with neighborhood A_i, putting no edges between any gadget vertices. The result is triangle-free, even when the A_i overlap. Its exact independence number is

    max over J subset of {i:m_i>0} [sum_{i in J} m_i + alpha(G - union_{i in J} A_i)].

Indeed, take the set of occupied types J in an independent set; adding all remaining clones of those types preserves independence and does not change the forbidden old vertices. Conversely take all clones of those types together with a maximum independent set of the indicated old residual. The empty type set gives alpha(G). Thus a vector of multiplicities is feasible for the rank cap a iff for every nonempty J contained in its positive support,

    sum_{i in J} m_i <= d(union_{i in J} A_i).

For EVERY feasible vector, sum_i m_i <= b by the rank-a order envelope. This is the exact union-capacity obstruction for independent grafts, rather than the earlier sufficient test that each selected type alone has a large deficit. No submodularity of the rank loss is assumed.

More generally, an oversized triangle-free gadget K with independent neighborhoods P(p) disjoint across gadget edges has a nonempty independent J in K and an independent old set I avoiding the entire union of P(p), p in J, with |I|+|J|>a. Otherwise decomposing an arbitrary independent set in the graft proves rank <=a, contradicting the order envelope.

## Two-blocker inequality with overlaps

For independent A,B in G put r=d(A), s=d(B), t=d(A union B). Monotonicity gives t>=max(r,s). The maximum feasible number of independent clones using these two types is EXACTLY min(r+s,t). The upper bound is immediate from the singleton and joint constraints, including when only one type is used. For the lower bound let m=min(r+s,t), x=min(r,m), y=m-x. Then x<=r, y<=s, and x+y<=t, and the empty or single-type cases are valid as well.

Consequently

    min(d(A)+d(B), d(A union B)) <= b.

In a rank-extremal witness b=z. In particular if d(A)+d(B)>z then there exists an independent set of size at least a-z avoiding A union B in G. This holds even if A and B have a large intersection; the preceding complete-bipartite graft argument did not control this joint avoidance rank. The earlier disjoint-blocker inequality is stronger when A and B are disjoint; the two constraints should be retained together.

## A finite Helly-type constraint at full deficit

Suppose b<=a, A_1,...,A_q are independent neighborhoods, d(A_i)>=b for every i, and 1<=q<=b+1. Choose b+1 clones including each of the q types at least once. Any nonempty proper clone subset has size at most b and is covered by at least one full-deficit blocker, so its old rank plus its size is at most a. The graft exceeds the order envelope by one. It must have an independent set of size >a. Its selected gadget part must therefore be the ENTIRE set of b+1 clones, and its old part must avoid all A_i. The old part has size at least a-b; since it avoids a full-deficit blocker its size is at most a-b. Hence

    alpha(G - union_{i=1}^q A_i) = a-b.

In particular in rank-extremal H, every nonempty family of up to z+1 full-deficit independent blockers in G=H-Z is simultaneously avoidable by an independent set of size a-z. This is a (z+1)-wise constraint, not an assertion for arbitrarily large families or that the family is Helly in the ordinary pairwise sense. When z=1, independent blockers of maximum sets in the punctured graph have pairwise joint avoidance rank exactly a-1.

There is a useful mixed version. If Z is independent, take q full-deficit blockers and any subset Y of Z of size z+1-q. Attach q independent gadget vertices assigned to those blockers and z+1-q assigned to the original neighborhoods N_G(y), y in Y. Since H contains Y as an independent set, any subcollection of the latter neighborhoods has deficit at least the size of that subcollection. Any proper subset involving a full-deficit blocker has deficit at least z, which is at least its size. The enlarged graft forces a maximum old part of size a-z avoiding all q blockers and N_G(Y). Adding Y yields an independent set in H avoiding the q blockers of size a-q+1. In particular any two full-deficit blockers in an independent puncture admit joint avoidance of rank at least a-1 in H, with a specified z-1 subset of the puncture in the avoiding set.

For clarity, full deficit in a rank-extremal H is a strong assumption: any independent A in G is avoidable by some maximum independent set of H, by the earlier one-vertex extension argument. Thus d(A)<=alpha(H[Z])<=z. Existence of a full-deficit blocker with z>0 forces Z to be independent and extendable to a maximum independent set. The results do not assume that such blockers exist for every puncture.

## Consequence for general capacities

For arbitrary neighborhoods with multiplicities summing to b+1, some nonempty subcollection of clone types violates its own summed capacity. If every singleton has deficit at least d, the violating clone subcollection has more than d vertices. In particular if the capacities of all proper clone subsets are sufficient, the whole union must be avoidable at rank >=a-b. For deletion-critical rank-extremal witnesses and z of logarithmic order this gives a microscopic joint-rank constraint rather than a mere separate-blocker estimate.

These exact inequalities may constrain any proposed model of maximum-set traces through independent blockers; an argument converting them to a macroscopic Ramsey bound remains missing. Next look for a construction of many blockers with provably large union deficits, or an independent obstruction using the full-rank avoidance family. Do not treat the finite audit or order-envelope reformulation as a proof of the Ramsey root.

## Formal scope

UnionBlockerGrafting.lean reuses the finite sum-type graph construction of RankExtremalGrafting.lean, proves the oversized-gadget witness, the exact z+1 strongest-blocker joint avoidance theorem and the two-blocker clone order inequality. The general multiplicity optimization and mixed-puncture consequence are mathematical proofs above. The source is a research candidate until the pinned compiler and axiom printout are inspected; no OMA.solution or official prize filing.
