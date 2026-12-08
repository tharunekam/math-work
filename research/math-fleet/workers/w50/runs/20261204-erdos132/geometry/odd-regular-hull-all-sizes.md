# All odd regular convex hulls

If the extreme vertices of a finite real planar set form a regular polygon of odd order h≥3, at least two distinct distances have unordered multiplicities between one and n for n≥5. The points on sides and in the interior are arbitrary. The triangle and pentagon were treated separately. The proof below covers every odd h≥7 without a small-order classification.

Normalize the outer vertices H to the unit circle about O. Put θ=π/h, a=cos θ, D=2cos(θ/2), d=2cos(3θ/2), b=cos(3θ), c=cos(5θ), and F=2cos(5θ/2). The first three decreasing chord lengths of H are D,d,F. Suppose only D is rare. The second length of the entire set must occur on H by the [disk-contact count](https://github.com/tharunekam/math-work/commit/8105e1ec3ac99ef6393c90cfda7c8644d17b6951); consequently it is d and has exactly h hull pairs. There are no d-pairs within the noncorners I. Every point of I lies in the intersection of the closed d-disks about H. A point reaching d is called covered. Its farthest corners are the closest in angle to its opposite direction from O, so at most two can tie, and a double tie uses consecutive corners. Let j be the number of doubly covered sites, u the uncovered count. Counting the d-pairs gives m_d=n+j−u, so j>u and at least one double contact is present.

The maximum possible modulus in this disk intersection is
```
    R=√(d²−1+a²)−a,       R²+2aR+1=d².
```
Indeed one corner lies within angle θ of the opposite direction and equality is possible precisely opposite the bisector of two consecutive corners. For odd h these bisector-opposite directions are the h original vertex rays. Thus all j double contacts form a subset J of a concentric, aligned regular h-gon of radius R. Each singly covered site has modulus at least d−1 by the triangle inequality. We have 0<d−1≤R<1 (for the upper bound compare d²=2+2b with 2+2a). The two d-corners of a double contact are followed by two corners at distance
```
     E=√(1+R²+2Rb).
```
All other distances from that site to the outer corners are at most √(1+R²+2Rc).

The exact inequalities used below are
```
  L² := 1+(d−1)²+2(d−1)cos(2θ) > 4(d−a)² ≥ 4R²,
  DR > F,    DR > 1,
  √(1+R²+2Rc) < DR < E,
  R+R₂ < DR,    where R₂=√(E²−1+a²)−a.
```
The accompanying rational polynomial certificate proves these uniformly, including h=7. For clarity, DR<E follows from the exact identity E²−D²R²=(1−R)²(1+R). The inequality with c follows by subtracting 2R(b−c) from E² and using (d−1)(b−c)>(2−d)². For the last inequality evaluate x²+2ax+1−E² at x=(D−1)R. It equals R times D(D−2)R+2(a(D−1)−b), with the factor in parentheses positive since R<1, D<2 and D(D−2)+2(a(D−1)−b)>0. The polynomial is strictly increasing for x≥0.

Write e for the third length of A. Since J is nonempty, e≥E. If a singly covered site exists, besides its unique farthest corner a second corner is within angle 2θ of its opposite direction. Its distance to that corner is at least L and strictly below d. Thus e≥L, which exceeds both 2R and E. For the second comparison use d²−L²=2(d−1)(1−cos(2θ)), d²−E²=2R(a−b), and a−b=2a(1−cos(2θ)) with 2a>1. Now e occurs only between H and I: all internal distances are at most 2R, and the smaller hull lengths are at most F<2R. Moreover no double contact sees e since its non-d distances are at most E. Each hull corner sees at most two covered sites at e by the [angular pin lemma](https://github.com/tharunekam/math-work/commit/f081c79a139cf4521c0844d75710e23dbcfbbe83). Each noncorner sees at most two hull corners at e because e>1 and any three hull corners have unit circumradius. Therefore both m_e≤2h+2u and m_e≤2(n−h−j) hold. Their average is n+u−j<n, a contradiction.

Thus every covered site belongs to J, and n=h+j+u. No e-pair inside I can involve an uncovered site since its closed e-disk contains the entire set, with every noncorner strictly inside. The diameter of J is at most DR, strictly below E. Hull lengths below d are below DR. Consequently if e>E, the only possible e-pairs are H to uncovered sites, at most 2u<n. We may assume e=E. There are exactly two E-spokes from each point of J to H and at most two from each uncovered site. Abundance forces 2j+2u>h+j+u, hence j+u>h. Since u<j, we have j>h/2.

The length DR is now realized: the selected rays of J and their image under a maximal-chord rotation must intersect because each occupies over half of the h rays. Let f be the greatest realized length strictly below E, so DR≤f<E. This interval contains no hull chord, and no H-to-J distance because all those smaller than E are bounded by √(1+R²+2Rc)<DR. All uncovered sites are within distance E of every corner, so their modulus is at most R₂ by the same disk formula. Any pair in I involving an uncovered site has distance at most R+R₂<DR (also R₂<R). Hence the only possible f-pairs are diameter pairs on J and H-to-uncovered pairs. The former contribute at most j, and the latter at most 2u because f≥DR>1. This gives m_f≤j+2u<n as u<h, the final contradiction.

The proof uses the [pentagon case](https://github.com/tharunekam/math-work/commit/5d700caa6dd648b6085dd3cf6d54c53f1374efb1) and the [triangle case](https://github.com/tharunekam/math-work/commit/ef09b011a8fe1574fdf48ca8b494263faa817af7) for the two smaller odd hull orders. The calculation is reproducible in `odd-regular-hull-polynomials.py` with a factor and sign certificate. The incidence geometry has no whole native receipt. The unrestricted finite conjecture remains open.
