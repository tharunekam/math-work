# Uncovered sites have no internal third-distance edges

Let D>d>e be the largest three distances. Keep the notation h,a,t,u,j from [the multiple-contact count](https://github.com/tharunekam/math-work/commit/c480593dfd12fded41663e51554e3f89d515efc3). Every noncorner z with no d-neighbor has no D-neighbor either, so **the entire configuration lies inside the closed e-disk about z**. Any noncorner of the configuration lies strictly inside that disk by strict convexity. Hence every e-neighbor of z is an extreme hull vertex. In particular the internal e-pair bound improves from 2a+u−j to **2a−j**. For example, when u=0 nothing is lost at this step.

Sum the four e budgets from the angular and disk arguments: among corners at most a+10(h−a)/3, from corners to covered noncorners at most 2h, from corners to uncovered at most h+u, and within the noncorners at most 2a−j. Since h+u+1≤t+j, this gives
```
   m_e ≤ 16h/3 − a/3 + t − 1.
```
For the strictly convex polygon of h corners, t≤4h/3 and t≤h+m≤h+a, with m the diameter count. For a≤h/3 the latter gives m_e≤19h/3+2a/3−1≤59h/9−1. For a≥h/3 the former yields m_e≤20h/3−a/3−1≤59h/9−1. Thus a one-rare configuration necessarily satisfies **9(n+1)<59h**. This quantitative argument is for at least three distinct distances; the small-cardinality exceptions already satisfy the displayed hull-size restriction if it is relevant.

For four hull vertices the sharper complement count gives m_e≤9−m+2a+min(3u,4), with u≤t+a−5. The unique-diameter, triangular-diameter-endpoint and four-diameter cases give at most 17 or are separately solved. For m=3,a=4 the bound is 18. For two disjoint diameters a=4, if u≤1 the bound is 18. If u≥2, abundance forces t≥3. The case t=4 is a square. At t=3 one has u=2 and the hull is a cyclic isosceles trapezoid as in the preceding proof. Neither uncovered site can have three e-neighbors on H: it would be the circumcenter O, at distance e from all four. Since O belongs to the convex hull of the corners, take convex weights λ_i with Σλ_i P_i=O. For any other uncovered w one has
```
   Σλ_i |w−P_i|² = |w−O|² + e² ≤ e²,
```
which forces w=O. Thus both uncovered sites have at most two hull neighbors each and m_e≤15+(4−2)=17. In all cases the general quadrilateral threshold improves to **n≥18**. Together with the classified small orders, the sole remaining size for an arbitrary four-corner hull is n=17. No hypothesis on arithmetic, collinearity of noncorners, or rational slopes appears.

More precisely an unresolved n=17 quadrilateral must have either (i) three diameters and all four corners active, or (ii) two disjoint diameters, and the e-incidences to uncovered sites exceed their number by at least three. This is an ordinary proof; the full canonical conjecture is still open.
