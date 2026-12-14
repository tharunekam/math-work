# Finite boundary collision corollary at eta=8/D

Written consequence of ROBUST-BOUNDARY-SPOKE-BUDGET.md (d9463f137ed6aa6277a8109ee0b1f50e851411e7), not independently reviewed or kernel checked.

Let A be an original triangle-free global optimizer of diameter D>=40000. Fix any translated or rotated exact unit triangular lattice. Set eta=8/D and epsilon<=1/200. For each boundary site having both incident lengths <=1+eta and an inward unit neighbor within epsilon of the lattice, choose one such neighbor. Let m count original boundary edges longer than 1+eta, u count boundary vertices lacking such inward unit attachment (irrespective of boundary lengths), B count bad vertices in the robust spoke theorem, and C count surviving good-good transitions with the SAME chosen interior neighbor. Thus B<=2m+u.

Since b<=P<=pi D and each surviving good-good noncollision length excess is at most 8/D, E_*<=8pi. This uses the ordinary convex perimeter bound, not an assumed small boundary excess for the entire original hull. Apply the diameter-gap inequality with r=3, G=0, tau=1/20. Its hypotheses hold since eta<=1/5000 and eta+tau+2epsilon<=0.0602<sqrt(3)-1. The coefficient of B+C is at most 2+20(pi/3+2eta)<23; the angular term is at most 3pi*0.0602 D<0.57 D; the constant 6+200 E_*<=6+1600pi<5040. Therefore

    D <= 23(B+C)+0.57D+5040.

At D>=40000, 0.43D-5040>=0.304D>23D/80. It follows that

    2m+u+C >= B+C >= D/80.

In particular, either 2m+u>=D/160, or C>=D/160. In the second case the collision extraction yields at least D/1120 site-disjoint original triangles with two exact unit sides and a third side in (1,1+8/D]. Every nonunit squared side excludes all rational denominators q<D^2/(16D+64). This is an additional conditional boundary-local alternative, not a matching disjoint from the earlier bulk matching, and not an exact-triangle proof. No hypothesis that original sites actually lie on the reference lattice is used. No claim that true optimality forces small m or u is made.

The choice of q_i matters; the inequality holds for every choice satisfying the conditions. If a reference attachment assignment can be found with zero collisions, then the bound forces 2m+u>=D/80 directly. A route to progress is to bound shared-neighbor transitions via an injective attachment matching or to exploit the collision triangles in a global boundary refill. Root remains open.
