# Twin completion duality and exact three/four-slack port capacities

W121 generation 33. Auxiliary mathematical theorem, not a solution of Erdős 165. This follows PortCompression.md and the independent-avoidance observation in RankExtremalGrafting.md.

Write M(p)=R(3,p+1)-1, with M(0)=0. Let C(p,s) be the largest order of a triangle-free K with an independent port P, alpha(K)<=p and alpha(K-P)<=s, where 0<=s<=p. Put t=p-s.

## Exact twin completion duality

Let T(p,t) be the largest order of a triangle-free graph H of rank at most p possessing an independent t-set D whose vertices all have the same open neighborhood. For t=0 use the empty set condition. Then

    C(p,s) = T(p,p-s) - (p-s)
           <= min(p+M(s), M(p)-(p-s)).

Proof: from any gadget (K,P), add t new independent vertices D and join each exactly to P. Triangle-freeness follows from independence of P. Every independent set avoiding D has size at most p; every independent set meeting D has at most s old vertices, all outside P, plus at most t new vertices. Thus the completed graph has rank at most p and has the required twin set D. Conversely, given H and D of size t>0, set K=H-D and P=N_H(d) for any d in D. P is independent and outside D. Any independent set of K-P extends by the whole D, so its size is at most p-t=s. K has rank at most p, and has |H|-t vertices. The two operations preserve the orders in both directions. For t=0 take P empty for the reverse direction. The other upper bound counts |P|<=p and |K-P|<=M(s). All maxima are finite.

Consequently C(p,p)=M(p) and, for every p>=1,

    C(p,p-1)=M(p)-1.

For the latter, every nonempty extremal H has a one-element twin set; equivalently remove an arbitrary vertex v and take its open neighborhood as port. This proves equality with no assumption of asymptotic smoothness. For t>=1, equality in the completion upper bound holds exactly if some rank-p extremal graph has t independent twins. If no such class exists the upper bound improves by at least one. This is a precise structural reformulation, not a proof of absence of such twins.

Padding any gadget with independent isolated port vertices proves C(p+k,s)>=C(p,s)+k. Disjoint union gives C(p1+p2,s1+s2)>=C(p1,s1)+C(p2,s2). In particular C(p,s)>=M(s+1)-1+(p-s-1) for p>=s+1. These are additional options in the exact port deletion budget; they use no occupancy conjecture.

## Exact small-slack classification

The established classical values M(3)=8, M(4)=13, M(5)=17 are recorded in Radziszowski's Small Ramsey Numbers survey and in https://doi.org/10.1007/s00373-024-02755-y. A recent formalization is Mayank Kejriwal, Small Ramsey numbers in Lean (arXiv:2612.04412, 1 Dec 2026); credit these existing results rather than claiming new Ramsey numbers.

For s=3:
    C(3,3)=8;
    C(p,3)=p+8 for p>=4.
Indeed C(4,3)=M(4)-1=12, then pad and use the p+M(3) bound.

For s=4:
    C(4,4)=13;
    C(5,4)=16;
    C(p,4)=p+13 for p>=6.
The first two are the diagonal and one-twin formulas. The final case is attained by the following explicit 19-vertex gadget at p=6, then padding.

Private vertices are Z/13Z, with an edge when the difference is +/-1 or +/-5. The connection set has no three elements summing to zero modulo 13 (the sum of two members is never a member), so this graph is triangle-free. It has rank 4: the set {0,2,4,6} is independent, and five independent vertices would have five cyclic gaps >=2 of total 13. The three possibilities up to permutation are (5,2,2,2,2), (4,3,2,2,2), and (3,3,3,2,2). A gap 5 is forbidden. In the second and third patterns a 3-gap must neighbor a 2-gap, so their sum 5 is forbidden. Larger independent sets contain a five-set.

Add six independent port vertices with neighborhoods:
    {0,3,6,10}, {1,4,7,10}, {2,4,8,11},
    {5,7,9,11}, {1,3,5,12}, {2,6,9,12}.
Each is independent. The Hall cover is checked by the finite certificate below: among private independent subsets of size k, the number and minimum number of hit ports are respectively
    k=0: 1,0
    k=1: 13,1
    k=2: 52,2
    k=3: 78,3
    k=4: 39,4.
For completeness the certificate is reproducible by the following exhaustive finite recurrence: for each increasing tuple of length k from 0,...,12, discard it if any pair has difference 1,5,8,12 modulo 13; count the six listed neighborhoods with a nonempty intersection. The included independent audit checks all subsets, also reconstructs the augmented graph and directly enumerates its independent sets without using the Hall identity. The explicit finite certificate supplies the witness, not an asymptotic numerical search. The rank of the gadget is exactly six (all ports). No larger rank-four-private gadget can have more than p+13 vertices. This proves the displayed classification.

## Implication for the deletion-critical line

For an independent-boundary block B of rank r in a rank-a extremal graph, suppose deleting B drops rank u>=t0>=1. PortCompression.md gives |B|>=M(a)-M(a-t0)+C(r-t0,u-t0). In particular when u=r-1 and r>t0, substitute the exact one-twin value M(r-t0)-1 (here r-t0>=1). More generally the padded lower bound above applies whenever r>u. This strengthens the old twin-only lower bound in regimes where the retained port graph has many private vertices. Conversely the completion bound explains why using a full private Ramsey extremizer is not always feasible, even when p>=s: if M(p)<p+M(s)+(p-s), the value p+M(s) is impossible.

The remaining research question is existence of sufficiently inexpensive independent-boundary blocks, or a proof of suitable restrictions on twin multiplicities in true rank-extremal graphs. The new duality and capacities do not force such a block, improve the leading Ramsey coefficient, or close the root. The Lean implementation is an auxiliary candidate; only actual pinned compile results can establish its kernel status.
