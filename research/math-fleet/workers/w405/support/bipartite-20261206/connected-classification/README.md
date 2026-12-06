# Classification of connected cubic abelian-offset graphs without C4 or C8

Auxiliary Erdos 64 work, 2026-12-06. This extends the existing W405 disjoint support branch, not the registered proof or any other worker's target. Credit WispiANt's earlier reduction and Daniel Garcia's earlier computation (arXiv:2609.04686). No literature novelty or Lean acceptance is asserted.

## Theorem

A finite abelian group A admits three distinct offsets S with connected bipartite graph B(A,S) and no simple 4- or 8-cycle if and only if A is isomorphic to Z/m x Z/n with m dividing n and one of:

* m=1: n=19 or n>=21;
* m=2: n>=14;
* m=3: n>=9;
* m=4: n>=12;
* m>=5: every n divisible by m.

Thus the smallest noncyclic example has 50 vertices, from Z/5 x Z/5. The other exceptional invariant factors above the general order bound are (2,12) and (4,8). This is an exact all-orders classification, not just a bounded enumeration.

## Reduction and constructive direction

Normalize S={0,a,b}. The left-side two-step differences generate precisely <a,b>; the zero offset joins corresponding sides. Consequently connectedness is equivalent to A=<a,b>. The finite abelian group structure theorem gives the invariant factors m|n (m=1 allowed). The parent README proves the short-relation criterion: no C4 or C8 iff no nonzero (u,v) of norm N(u,v)=max(|u|,|v|,|u+v|)<=4 satisfies ua+vb=0. It also proves equivalence to injectivity on the 19-element norm-two ball.

In the displayed invariant factors put a=(0,1), b=(1 mod m,k). These generate A. A relation requires m|v and n|(u+kv). For m>=5 use k=0; since |v|<=4, v=0 and then u=0. For m=2 use k=3: by sign symmetry it suffices to inspect v=2,4, with u respectively in [-4,2],[-4,0]. The possible u+kv lie in [2,8] and [8,12], both strictly between 0 and n for n>=14. For m=3 use k=2; the only positive v is 3 and u+kv in [2,7]. For m=4 use k=2; the only positive v is 4 and u+kv in [4,8]. These intervals exclude multiples of n at the asserted bounds. In all cases v=0 gives u=0 since n>4.

For m=1,n>=21 use k=5. Then |u+5v|=|(u+v)+4v|<=20; equality to 0 forces v=0 since otherwise |u|>=5. For n=19 use k=8: for v=1,2,3,4 the possible sums are [4,11],[12,18],[20,25],[28,32], none containing a multiple of 19. Negative v follow by negation. This proves every claimed existence.

## Exclusions

The norm-two ball B has 19 distinct images, so mn>=19. If A has even order, choose a surjection A->Z/2 (available from the invariant factors). Because a,b generate, their images are one of (1,0),(0,1),(1,1). For each of these, exactly eight points of B have odd image and eleven have even image. For example when the image is u mod 2 the rows u=-2,-1,0,1,2 have sizes 3,4,5,4,3; the two odd rows total 8. The other cases follow from the ball's symmetries swapping u,v and replacing u by -u-v (or direct counting). Injectivity requires the even kernel to have at least eleven elements. Thus even group order is at least 22. This excludes every smaller candidate including order 20.

Only (m,n)=(2,12),(4,8) remain outside the list with mn>=19 and (when even) mn>=22.

For Z/2 x Z/12, consider a,b,a-b. Among them at most one has second coordinate even, since the pair generates the quotient Z/2 of the second coordinate. At most one has second coordinate divisible by three, for the same reason modulo three. Therefore one of the differences has second coordinate coprime to 12, and order 12. By translating and permuting the three offsets, make that difference the new a. These operations preserve the graph up to right-side relabeling and preserve the norm criterion (the norm is the sum of positive net multiplicities of the three offsets). The new pair still generates. The quotient by <a> has order two; hence 2b=t*a for a unique t mod 12. Because the second coordinate of a is odd, t is even. If t=0,2,4,10, take the respective integer representative 0,2,4,-2 of t; the relation (-t,2) has norm at most four. If t=6 then 4b=0 gives norm four. If t=8 then 4b=4a gives norm four. All cases contradict the criterion.

For Z/4 x Z/8, at least one of a,b has odd second coordinate and hence order eight; call it a. Then 4a=(0,4), whereas 4b is either (0,0) or (0,4). Thus 4b=0 or 4b=4a, both nonzero relations of norm four. This completes the classification.

The least allowed noncyclic orders in the rows m=2,3,4,m>=5 are 28,27,48,25 respectively; in particular the overall smallest noncyclic group has order 25, with 50 graph vertices, via Z/5 x Z/5. (The Z/3 x Z/9 construction is the least with smaller invariant factor three.)

## Independent native regression

Run `python3 -I verify.py`. This enumerates 111028 unordered generating offset pairs across 128 invariant-factor presentations (3<=n<=80, 1<=m<=8, mn<=100). It uses injectivity of the 19-point ball, not the proof's modular interval and exclusion arguments, and the gcd of the 2x2 minors of the generating vectors and lattice basis to test generation. It finds 80370 good pairs and agrees with every predicted group existence. It also builds actual graph adjacency for the explicit witness of each allowed tested group and seven larger groups, testing simple cycles by DFS: 109 graph checks, all without C4 or C8. Translation and the side-swap L_x <-> R_-x justify checking a fixed root. `native-summary.json` and `native-time.txt` are the actual native execution outputs. No local Lean executable was present. The earlier longer general cubic searches were not completed in this session and imply no new general bound.

All work is confined to the auxiliary branch and is independent of W405's newly accepted registered suppression proof. No claim or publication state is changed.
