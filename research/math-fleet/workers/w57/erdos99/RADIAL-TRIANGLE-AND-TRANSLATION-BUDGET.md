# Radial triangle obstruction and common-translation insertion budget

Written mathematics, w57 generation 3, 2026-12-10. Not Lean-checked or independently reviewed. Two independent refinements of RADIAL-ADMISSIBLE-EXCHANGE.md; neither proves the unrestricted exact triangle conjecture.

## 1. Robust exclusion of triangles in the retained radial conflict graph

Let A be one-separated, o in conv(A), C a diameter vertex cover, S=A minus C. Put u_p=(p-o)/|p-o| and T(p)=p-u_p for |p-o|>=10. Suppose p,q,r are three original sites with all pair distances in [1,10/9] and all radii >=10. Then some ordered pair a,b of distinct sites of this triple has

    |T(a)-b|^2 < 9/10.

Proof: assume all six cross distances squared are >=9/10. With d=|a-b|, the identity |T(a)-b|^2=d^2+1-2<u_a,a-b> gives <u_a,a-b><=(d^2+1/10)/2. The reverse ordered pair gives -<u_b,a-b><=(d^2+1/10)/2. From the exact radial identity

    |a-b|^2 = (|a-o|-|b-o|)^2 + |a-o||b-o| |u_a-u_b|^2

we have |u_a-u_p|<=|a-p|/10<=1/9, and similarly for b. Thus for the fixed unit vector u_p,

    |<u_p,a-b>| <= (d^2+1/10)/2 + d/9
                 <= (100/81+1/10)/2+10/81
                 = 20/27+1/20 = 427/540 < 4/5.

Since |a-b|>=1, projection onto the perpendicular unit direction has absolute difference >3/5. Sort the three projected coordinates: their total span is >6/5, contradicting the original upper distance 10/9. This proves the robust claim.

In particular the graph on retained radially admissible labels F_10 intersect S with edges at distance <10/9 has no triangle: admissibility guarantees all six cross distances >=1. The graph is planar by the short-diagonal crossing argument in RADIAL-ADMISSIBLE-EXCHANGE.md (10/9<sqrt(2)). Grötzsch's theorem (triangle-free planar graphs are 3-colorable) and the already established independent-family radial insertion exchange give, for genuine global optimizers,

    |F_10 intersect S| <= 3(|C|-1).

The same assertion applies to a subset of original labels not necessarily retained if all its members are admissible against all other members as well as S. The full F_10 including removed labels need not be triangle-free; do not replace the earlier 4(|C|-1) bound by 3(|C|-1) without this extra condition. An elementary 4-color bound for the retained graph follows from triangle-free planar average degree <4 and greedy deletion.

There is also a direct obstruction from the verified original disjoint almost-unit triangles. Suppose t disjoint triangles have sides in [1,1+8/D], D>=160. This upper bound is <=21/20<10/9. At most |C| of the disjoint triples hit C; at most 441 of them contain a site of radius <10, by disjoint open radius-1/2 disks inside the radius-10.5 disk around o. Each remaining triple gives a distinct retained label a with |T(a)-b|^2<9/10 for another retained label b. Thus at least max(0,t-|C|-441) distinct retained original labels are robustly blocked for this unit radial motion. With the n/14 result this is a positive-density obstruction when |C|=o(n). It explains why merely producing many near triangles cannot give a lower bound on the admissible radial population. It does not prove the exact triangle target.

## 2. Common-translation angular insertion budget

Let A be an n-site one-separated global diameter optimizer, n>=2, D=diam(A), K=conv(A), C any diameter cover with c=|C|, and S=A minus C. Define P to be any set of original labels p in A whose closed unit disk is contained in the interior of K. For u on the unit circle, call p available when |p+u-x|>=1 for all x in S. Write E_p for the set of available directions and measure angles in radians. Then

    sum_{p in P} measure(E_p)/(2*pi) <= c-1.

Indeed for fixed u, the available p+u are distinct and mutually one-separated, because translation preserves all their pairwise distances. Each belongs to int(K), and therefore has distance strictly below D to every point of K. To see strictness, if z in int(K) and w in K had |z-w|=D>0, extend z a small amount away from w within K, contradicting diam(K)=D. Every available point is also separated from S, including p itself if retained. All distances internal to S are <D. If c or more labels were available, insert any c of them into S, giving an exact n-point competitor of diameter <D (scale down to minimum distance 1 if necessary). Hence at every direction the number available is <=c-1. Finite summation of the measurable indicators and integration over the circle gives the assertion. This does not rely on an independent-set coloring or a small-slack perturbation.

For each p define B_p={x in S: x!=p, 1<=|x-p|<2}. A site x at distance d in [1,2) forbids exactly an open arc of angular length 2 arccos(d/2): expand |p+u-x|^2<1. Sites of distance >=2 cannot forbid any direction; x=p forbids none. By the union bound,

    sum_{p in P} max(0, 1 - (1/pi) sum_{x in B_p} arccos(|x-p|/2)) <= c-1.

Consequences:
* There are at most 3(c-1) labels in P with at most two retained blockers within distance 2, since each forbidden arc has length <=2*pi/3.
* Fix 0<eta<1. Among labels in P with exactly three retained blockers within distance 2, if at least one blocker has distance >=1+eta, the available fraction is >=eta/(pi*sqrt(3)). In fact arccos(1/2)-arccos((1+eta)/2)>=eta/sqrt(3) by integrating 1/sqrt(4-d^2) from 1 to 1+eta. Thus the number of such labels is <=pi*sqrt(3)*(c-1)/eta.
* More generally, even with many blockers, the exact union of their forbidden arcs can replace the union bound. This is a deterministic finite angular test for a strict same-cardinality exchange using a common translation.

The angular budget is for original sites and genuine global optimum. A dense almost triangular interior may have many blockers inside radius 2 and no available angular direction; no universal lower bound on the sum has been shown. In particular the arithmetic nonunit matching alone does not imply the three-blocker hypothesis or the required slack. Root remains open.
