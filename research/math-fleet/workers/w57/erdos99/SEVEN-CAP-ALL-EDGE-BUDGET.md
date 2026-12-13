# Seven-cap exclusion and the sharper all-edge Voronoi budget

2026-12-13. Supporting research for w57-erdos99-20261205; observed generation 5, STATE IN_PROGRESS and CLAIM continuation HANDOFF_READY. No foreground takeover. Written mathematics, not independent review or Lean acceptance.

## 1. At most seven cap neighbors, and seven implies no short neighbor

Let A be any finite one-separated planar set, r=1/sqrt(3), and truncate the Voronoi cell at p by the radius-r disk. Call a site q!=p a cap neighbor if its distance to p is at most 2r (zero-area caps allowed). For two cap neighbors with radii a,b in [1,2r], their smaller angular separation theta satisfies cos(theta)<=(a^2+b^2-1)/(2ab). This expression increases in each variable on that rectangle: the derivative in a has sign a^2-b^2+1 >= 2/3, and similarly for b. Therefore cos(theta)<=5/8. If one radius <=101/100, the sharper bound is cos(theta)<7/12, by squaring the positive expression with a=101/100 and b=2r.

The alternating cosine Taylor lower bounds certify cos(89/100)>5/8 and cos(94/100)>7/12. Thus every cyclic gap between consecutive cap rays is >89/100 radians, even when the gap exceeds pi (the smaller angle bounds it from below). Eight gaps would sum to >2pi. If seven rays include a radius <=101/100, the two incident gaps are >94/100 and the other five >89/100; their sum exceeds 633/100>44/7>2pi. Hence there are at most seven cap neighbors, and in the seven case EVERY radius exceeds 101/100. In particular, for eps<=1/1200 a vertex with seven cap neighbors has no near neighbor.

## 2. Improved simultaneous local deficit

Write alpha(d)=acos(d/(2r)), alpha0=pi/6, f(t)=t-sin(t)cos(t), C(x)=r^2 f(alpha(sqrt(x))) for squared distance x in [1,4/3]. The cap interiors and the open angular arcs are pairwise disjoint, as proved in ALL-EDGE-CAP-BUDGET.md. The truncated cell area is pi*r^2 minus the sum of these cap areas. Its baseline a0=sqrt(3)/2 equals pi*r^2-6 C(1).

Set h=23/160 and c=2h=23/80. The derivative
    -C'(x)=(1/4)*sqrt((4/3-x)/x)
is at least h on [1,(1+1/1200)^2], by the exact rational square check. For 0<eps<=1/1200 let k be the number of near neighbors (distance <=1+eps). If there are at most six cap neighbors, pad their list with zero-area caps to six. Each near cap has deficit C(1)-C(d^2)>=h(d^2-1); each other cap (including a padded cap) has deficit >=h((1+eps)^2-1)>=2h eps, by monotonicity. Thus the cell deficit is >= c eps(6-k)+h sum_near(d^2-1).

If there are seven cap neighbors, k=0. Put alpha*=alpha(101/100) and s*=f(alpha*)/alpha*. Then alpha<=alpha* for every cap. Convexity of f on [0,alpha0] and f(0)=0 imply f(alpha)<=s* alpha, so the sum of cap areas is <=r^2 s* pi. Also s*<=s0=f(alpha0)/alpha0=1-3sqrt(3)/(2pi)<174/1000. On [alpha*,alpha0], f'(t)>=f'(alpha*)=2-(3/2)(101/100)^2. Therefore (f(t)-s*t)' >295/1000 there, where s=s*. Since f(alpha*)-s*alpha*=0, the deficit is at least
    6r^2[f(alpha0)-s*alpha0] > 2*(295/1000)*(alpha0-alpha*)
    >= 2*(295/1000)*sqrt(3)/100 > 6 c /1200.
The penultimate inequality follows from |alpha'(d)|>=sqrt(3) on [1,101/100]. This proves the same local bound in the seven case.

Consequently for EVERY original site the simultaneous inequality holds:
    area(V_p truncated)-a0 >= (23/80)*eps*(6-k)
                          + (23/160)*sum_near(d^2-1).
No good-wheel deletion or global optimality is required.

## 3. Original optimizer arithmetic theorem at eps=8/D

Use the notation and the plane triangle-incidence/Tutte-Berge bound of ALL-EDGE-CAP-BUDGET.md (090c7239cb0f1b9ae84fa9dc3c36a1d81eceec64). Let B=sum(6-k), S=sum of squared-distance excess over unordered near edges; for Q>=1 let m be the maximum matching size in the near graph of irrational squared distances or reduced rational denominator >Q. Assuming no exact unit triangle, the earlier geometric counting argument gives
    3m >= n-B/2-Q*S.
Summing the new local bound and using the enclosing isodiametric bound gives
    a0*n+2h*eps*B+2h*S <= pi*(D+2r)^2/4.
If Q*eps>=1/2, simultaneous absorption yields
    3m >= n-(Q/(2h))*(pi*(D+2r)^2/4-a0*n).
For an ORIGINAL globally diameter-optimal configuration, triangular lattice translation averaging gives n>=pi D^2/(2sqrt(3)). Hence
    m/n >= [1-(Q/(h D))*(1+r/D)]/3.
With D>=9600 and eps=8/D, the following separate choices all satisfy absorption and the strict scalar bound (use r<1):
    Q=D/16:        m>3n/16;
    Q=D/14:        m>n/6;
    Q=D/10:        m>n/10;
    Q=D/9:         m>n/14;
    Q=121D/1000:   m>n/19.
Every edge of each matching is strictly nonunit with length <=1+8/D, and simultaneously excludes all rational squared-distance denominators <= its row's Q. In particular this improves the previous written 39D/500 threshold for >n/19 in the same window. The underlying incidence lemma is used as a written result, not represented as a newly kernel-verified interface.

## 4. Conditional strict shortening, not merely a new minimizer

For ANY finite one-separated triangle-free set with D>=9600, use Q=D/10 and eps=8/D. If m<=n/12, then n-3m>=3n/4 and the same absorption implies
    n*(a0+2.15625/D)<=pi*(D+2r)^2/4.
Set a=4.3125/sqrt(3), delta=17/200. The difference
    (D-delta)^2*(1+a/D)-(D+2r)^2
    = (a-2delta-4r)D +delta^2-2delta*a-4r^2+a*delta^2/D
is strictly positive at D>=9600: bound its linear coefficient below by (0.3125/1.733)-2delta>0 and the constant below by -2delta*4.3125/1.732-4/3. The exact rational checker verifies positivity at the cutoff. Thus n<pi*(D-delta)^2/(2sqrt(3)); translated lattice disk averaging supplies at least n separated sites at diameter D-delta. Select exactly n and scale down if their minimum distance exceeds one. The result is a genuine strict competitor of diameter <=D-0.085. In particular, for original optimizers a vertex cover of the arithmetic-exception graph of size <=floor(n/12) forces an exact original unit triangle.

This does not bound that cover for arbitrary original optimizers. Tiny positive irrational strains remain possible under the displayed inequalities alone. The unrestricted root is open. No new formal verification is claimed; scalar checks are exact rational Python only.
