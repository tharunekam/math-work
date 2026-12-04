# Nine cocircular points force eight distances in a 16-point set

**Theorem.** Let a finite set of at least 16 points in the real Euclidean plane have no three collinear points. If at least nine of its points lie on one circle, it determines at least eight distinct positive distances. Both the circle and the other points are unrestricted.

Retain nine cocircular points and enough other points to obtain a 16-point subset. Normalize the circle to the unit circle, take all $k\ge9$ of its occupied sites in this subset, and denote their angles in $G=\mathbb R/2\pi\mathbb Z$ by $A$. Suppose at most seven positive squared distances occur. The angular difference set $C=A-A$ contains zero. Each positive chord distance accounts for at most two angular differences, which are negatives of one another. Thus $|C|\le15$. The chord palette of the circle sites consists exactly of the values $2-2\cos\delta$ for $\delta\in C\setminus\{0\}$.

## Angular structure

For $k\ge11$ an elementary argument suffices. Each $d=a-b\in C$ is represented by at least $2k-|C|>k/2$ ordered pairs of elements of $A$, since $A-a$ and $A-b$ are both $k$-subsets of $C$. For $d,e\in C$ the sets of starting sites in $A$ representing $d$ and $e$ therefore intersect. Subtracting the two endpoints gives $d-e\in C$. Thus $C$ is a finite subgroup and $A$ lies in a coset of $C$. Every element of $C$ actually occurs as a difference by its definition, so all chords of that regular polygon occur despite any missing vertices.

For $k\ge9$ use Kneser's addition theorem with $A$ and $-A$. If $H=\{g:C+g=C\}$, $h=|H|$ and $t=|A+H|/h$, the theorem gives

$$h(2t-1)\le |C|\le15,\qquad th\ge k\ge9.$$

The stabilizer is finite because translation acts freely on the finite nonempty $C$. Each finite circle subgroup of order $h$ consists of the $h$th roots of unity in multiplicative notation. The inequalities give exactly three possibilities:

* $t=1$ and $9\le h\le15$. Then $C=H$: containment follows since $A$ lies in one coset; the reverse inclusion follows from $0\in C$ and invariance under $H$.
* $t=2,h=5$. At least nine occupied sites in two cosets of five include a complete regular pentagon. The independently checked seven-distance pentagon-core bound excludes 16 sites (`../pentagon_d7/proof.md`).
* $t=3,h=3$. The circle sites fill all three cosets. In $G/H$ the three-point image $B$ has $|B-B|=5$, since Kneser gives $|C|\ge15$ and $|C|\le15$. The quotient difference set has trivial stabilizer by the choice of $H$.

The three cosets in the final case are an arithmetic progression in $G/H$. Indeed, for $B=\{0,x,y\}$ there are three differences up to sign, represented by $x,y,y-x$. If all three sign classes are different, at most one of them can be a singleton, since a circle quotient has a unique nonzero involution. Their union with zero has at least six elements, a contradiction. A repetition up to sign between these differences makes one of the three elements the midpoint of the other two. Write the translated image as $\{-t,0,t\}$. Its step has order at least six or is nontorsion: order below five gives fewer than five differences, and order five makes $B-B$ a nontrivial subgroup. After rotating the circle, the nine complex sites are

$$U_3 e^{-i\theta}\ \cup\ U_3\ \cup\ U_3 e^{i\theta},$$

where $U_3$ is the group of cube roots of unity and $\theta$ modulo $2\pi/3$ has order at least six or infinite. The five quotient differences give exactly 15 angular differences, with no antipodal one. A symmetric set containing zero and the unique nonzero involution would have even size. There are exactly seven distinct squared chords, so every distance seen by every additional point belongs to this seven-value palette.

Kneser's theorem in the required generality and stabilizer form is proved in Matt DeVos, *A short proof of Kneser's addition theorem for abelian groups*, Theorem 1. [Primary proof](https://arxiv.org/abs/1303.3539)

## One regular polygon coset

Write $m=h$ and let $z=e^{\pi i/m}$. Every chord of the regular $m$-gon occurs. Its squared palette is $D_m=\{2-z^{2u}-z^{-2u}:1\le u\le\lfloor m/2\rfloor\}$. Write $f=7-|D_m|$ for the remaining slots. A point off the circle and different from the center must see a repeated distance to the $k\ge9$ circle sites and so lies on one of their perpendicular bisectors. Those are among the symmetry axes of the full polygon. Rotating by $2\pi/m$ and allowing a signed radial coordinate gives representatives $q=r z^s$, $s=0$ for odd $m$, $s=0,1$ for even $m$, and $r\notin\{0,\pm1\}$. For a circle site $z^{2j}$ the squared spoke length is

$$r^2+1-r c_j,\qquad c_j=z^{2j-s}+z^{s-2j}.$$

Each projection $c_j$ has at most two preimages. Thus at least $\lceil k/2\rceil-f\ge2$ distinct old lengths occur among the spokes. Two distinct such lengths $d_i,d_j$ and the corresponding projections $a,b$ give $r=(d_j-d_i)/(a-b)$ with $r^2-ar+1=d_i$. `punctured_rings.py` tests every ordered pair of distinct lengths and every unordered pair of distinct projections, exactly in $\mathbb Q(z)$; ordering the lengths covers both correspondences. Each necessary signed radius is retained once. The sum of the multiplicities of all old spokes and of the $f$ most common fresh spokes is an upper bound on the possible number of selected circle sites. For radii passing this count the program tries every nine-vertex subset. It checks the distance count and exact collinearity of $q$ with two selected vertices. The determinant test uses equality of a complex product with its conjugate and exact cyclotomic arithmetic.

| Polygon order | Radii with two distinct old hits by axis class | Radii compatible with nine sites before testing lines | Radii after line tests |
| ---: | --- | ---: | ---: |
| 9 | 3 | 3 | 0 |
| 10 | 8, 0 | 0 | 0 |
| 11 | 0 | 0 | 0 |
| 12 | 8, 6 | 0 | 0 |
| 13 | 0 | 0 | 0 |
| 14 | 12, 0 | 0 | 0 |
| 15 | 6 | 0 | 0 |

For $m=9$ all nine vertices are required, and each of the three radii is on two seed-pair lines. Thus only the center can be off the original circle. There are at most $m+1\le16$ sites. To reach 16 would require the entire regular 15-gon and its center. The radial squared length one is absent from its seven chords: an angular separation of $\pi/3$ or $-\pi/3$ would require the polygon order to be divisible by six.

## Three equilateral triangles on the same circle

Index the three angular cosets by $p=-1,0,1$, with angles $p\theta+2\pi j/3$. A point of nonzero radius has repeated spokes exactly to seed pairs interchanged by reflection in its radial line. Because it needs at most seven spoke values from nine seeds, at least two different pairs must be interchanged. At least one pair gives the radial line angle $\alpha$ satisfying $2\alpha=e\theta\pmod{2\pi/3}$ with $e\in\{-2,-1,0,1,2\}$. These five classes are distinct by the step-order condition. The reflection sends coset $p$ to coset $e-p$ whenever that latter coset is occupied.

* For $e=\pm2$ only a single triangle is sent to itself. Its reflection fixes one vertex and swaps one pair. The eight distinct pinned values are too many.
* For $e=0$ the possible radial lines are the three axes through vertices of the middle triangle. Each already contains a seed, so at most three off-circle points in total can lie on their union. The center is included in this count if present.
* For $e=\pm1$ the reflection exchanges two of the triangles and sends the third outside the three occupied cosets. There are exactly three paired spokes, all from those exchanged triangles. One exchanged triangle and the unpaired triangle therefore give two **disjoint** triples of squared spoke lengths. Every triangle of radius one has the same first two pinned power sums at a point of radius squared $R$: they are $3(R+1)$ and $3(R^2+4R+1)$. The chosen triples must have equal ordinary and squared sums, and if either ordinary sum is six then $R=1$, contrary to the point being off the circle.

Write $x=e^{i\theta}$ and choose a primitive cube root $w$. The seven old chord values, multiplied by $x^2$, are

$$3x^2,\qquad 2x^2-w^j x^{2+l}-w^{-j}x^{2-l}\quad(l=1,2;\ 0\le j<3).$$

`triangle_cosets.py` tries every unordered pair of disjoint triples of these polynomials in $\mathbb Q(w)[x]$, 70 choices. A viable phase must be a common root of the difference of the two sums and the difference of the two sums of squares. Seven choices have a sum identically $6x^2$. For every other choice the gcd has no roots after removing factors at $x=0$, at a sum of $6x^2$, and at $x^{3j}=1$ for $1\le j\le5$. These removals exclude only undefined phases, unit-radius points and orders forbidden in the quotient. Thus every noncentral off-circle point would have to lie on one of the three middle axes. Nine circle sites and at most three extras cannot give 16, completing the proof.

The reduction leaves the unrestricted 16-point problem open for sets having at most eight points on each circle. For 17 sites the same eight-distance lower bound follows by selecting a 16-point subset with the nine cocircular sites retained.
