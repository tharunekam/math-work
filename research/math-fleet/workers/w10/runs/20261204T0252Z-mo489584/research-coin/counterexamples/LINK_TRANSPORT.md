# Exact constraints on links of optimal coin pairs in the eventual rank-three case

Assume the hypothetical period-one, eventual-maximum-three branch of MO489584, including uniqueness of every shortest multiset. Write A₂={n:f(n)≤2}. The archived periodicity result gives A₂ upper Banach density zero. The single-mate theorem says each denomination s has at most one partner t (possibly s itself) with s+t a coin. A two-coin multiset U is optimal exactly when its sum is not a denomination. For every optimal pair U, with sum u, define L(U)={s∈S:f(u+s)=3}. If s∈L(U), uniqueness implies that U with s adjoined is precisely R(u+s).

## Uniform finite pools and their exact source

Let E_X consist of the squarefree optimal triples whose totals are at most X. Given any interval of X integer cells containing M denominations, at most M unordered pairs from those coins are nonoptimal, by the matching rule. Every other unordered pair has its own distinct total in A₂ in an interval of at most 2X+1 cells. Thus sup_y |S∩[y+1,y+X]|=o(√X). Write A(X)=|S∩[1,X]|. The number of repeated-coin triple totals at most X is at most A(X)²=o(X). The totals in A₂ and the finite initial higher ranks are negligible as well, so |E_X|=(1−o(1))X along all X. This argument for removing the subsequence was supplied by the Lean runtime reviewer.

For any U and any E∈E_X missing L(U), its three different coins are all bad partners for the rank-two offset u. The signed-subset-augmentation theorem gives u+sum(E)∈A₂. The number of such edges is at most sup_y |A₂∩[y+1,y+X]|=o(X), uniformly in every optimal U. Each coin s can belong to at most A(X)² members of E_X. It follows that all L(U) have at least (1−o(1))X/A(X)² different coins up to X, uniformly in U. This tends to infinity. For every prescribed positive L there is one finite pool S∩[1,X] supplying at least L good extensions to *every* optimal pair, even pairs outside the pool. The error bound does not assert that a single generic triple meets all links simultaneously.

## Primitive three-to-two equalities propagate links

Suppose W is a multiset of three coins representing u=sum U, and supp(W) is disjoint from supp(U). Every two-element submultiset of W is optimal: a shortening to one coin, together with the omitted third coin c, would represent u by a pair containing c, incompatible with the unique optimal pair U. Distinct such W for the same U have disjoint supports. In fact, if they shared c, cancelling one c would give different two-coin representations of u−c, both optimal by the preceding sentence. This cannot happen. Repeated elements within W cause no issue.

For every occurrence c in W and P=W with one c removed, one has

    L(U) minus {c} ⊆ L(P).

Indeed, for t∈L(U), t≠c, a representation of sum(P)+t using at most two coins would give a representation of u+t using at most three with one occurrence of c. But its unique optimum is U together with t, whose support omits c. This also shows that any t paired with a constituent a of W by the one-mate rule lies outside L(U): replacing the occurrence of a and the added t by a+t gives an alternative three-term payment. Its other two occurrences are in W. They cannot both be absorbed by the one extra occurrence t in U with t adjoined, since both avoid the support of U. The pair link therefore propagates down all faces of every primitive triple, with at most one specified exception per face.

## The same good vertex persists along consecutive singleton events

Fix one optimal pair U, with sum u. Call n a singleton event if R(n) is a squarefree triple and exactly one of its coins, say s, is in L(U). The other two form a nonempty subset of the bad partners of U; therefore f(u+n−s)≤2. If f(n+u)=3, appending s shows that the unique R(n+u) contains s. If n+u is another singleton event, it has the very same good vertex s.

There is a constant K(u) such that no K(u) successive positions of an arithmetic progression of step u are all singleton events. Otherwise one coin s would occur in every optimum on the progression. Deleting it would place an arithmetic progression of the same length and fixed step u in A₂, contradicting its zero upper Banach density. Thus, in [1,X], at least X/K(u)−O_u(1) positions are outside the singleton event: split each residue class modulo u into disjoint runs of length K(u). Almost every position is a squarefree triple, and the uniform link-cover estimate removes o(X) zero-good events. Therefore a positive lower asymptotic proportion (at least 1/K(u)) of all totals are canonical squarefree triples containing two or three vertices of L(U). This positive bound depends on U. It rules out an exact fixed-pair behavior in which almost every canonical triple has precisely one good vertex.

The two-of-three face-extension bound proved independently by the fleet reviewer limits, for every fixed x, the opposite incidences (the number of good faces of a typical triple after adjoining x). The estimates above leave open the possibility that the links and their atypical edges change with the scale. No contradiction with positive-density multiple-good events for every fixed pair is established. None of these arguments solves MO489584.
