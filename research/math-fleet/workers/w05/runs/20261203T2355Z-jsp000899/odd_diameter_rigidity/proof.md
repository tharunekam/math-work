# One spare distance on an odd diameter cycle forces regularity

**Theorem.** Let \(m=2h+1\ge21\). If the diameter graph of \(m\) distinct planar sites is a cycle on all \(m\) vertices and the sites determine at most \(h+1\) distinct positive distances, then they are the vertices of a regular \(m\)-gon. The theorem has no congruence requirement on the odd order. It also applies to the sites on an odd diameter cycle of a larger set when the distance bound is imposed on those cycle sites and their induced diameter graph has the stated form.

## Two possible lengths per step

Every diameter endpoint is exposed by projection onto its incident diameter. The sites are therefore distinct vertices \(p_i\) of a strictly convex polygon in counterclockwise boundary order, indices modulo \(m\). Two diameter edges without a common endpoint cross: otherwise the two diagonals of their endpoint quadrilateral have total length greater than the sum of these opposite sides, which would exceed twice the diameter. For a fixed diameter edge, deleting its endpoints leaves a path on \(m-2=2h-1\) sites alternating across its supporting line, since all consecutive edges of this path cross the fixed edge. Thus the two open boundary arcs contain \(h-1\) and \(h\) vertices. Exactly the step-\(h\) chords form the diameter cycle.

The perpendicular bisector of the boundary side \(p_jp_{j+1}\) contains its midpoint and its common diametral neighbor \(p_{j+h+1}\). The two open boundary arcs between that side and this opposite vertex lie strictly on opposite sides of the bisector by strict convexity. For \(1\le k<h\), \(p_i\) is on the same side of the bisector of \(p_{i+k}p_{i+k+1}\) as \(p_{i+k}\). Hence, at each \(i\), the forward step lengths are strictly increasing for steps \(1,\ldots,h\); the same holds in the backward direction.

If there are only \(h\) distinct lengths, each chain uses them all, in order. With \(h+1\) lengths \(\lambda_1<\cdots<\lambda_{h+1}\), a step-\(k\) chord can only have length \(\lambda_k\) or \(\lambda_{k+1}\). In particular each boundary side and each step-two chord takes at most two possible lengths. Also, defining
\[
 E_k=\{i:\ |p_i p_{i+k}|=\lambda_{k+1}\},
\]
the two chains give
\[
 E_k\cup(E_k-1)\subseteq E_{k+1}\quad (1\le k<h).
\]
The first inclusion uses the forward chain from \(p_i\), and the shifted inclusion uses the backward chain from the common endpoint \(p_{i+k}\).

Normalize the diameter to 1 and orient the diameter star by the boundary step \(h\). A pair of consecutive unit edges has positive signed turn \(\pi-a\), \(0<a<\pi\), and their endpoints span a boundary side of length \(A(a)=2\sin(a/2)\). The star has winding of its tangent equal to \(h\), giving \(\sum a=\pi\). For completeness, all consecutive star triples have positive orientation throughout a deformation of the strictly convex vertices to regular ones. Place the origin inside the hull and let \(f\) be its Minkowski functional. For \(0<t\le1\), the positive homogeneous convex function \((1-t)f+t|\cdot|\) has strictly convex unit ball, since Euclidean triangle equality requires vectors on the same ray. Radially rescale the old vertices to these unit boundaries, and then on the circle interpolate the increasing vertex arguments to regular spacing. All signed turns remain strictly between 0 and \(\pi\) continuously. Their total is an integer multiple of \(2\pi\) throughout, and at the regular polygon equals \(2\pi h\). This recovers the claimed angle sum.

If all \(a\) agree, the star consists of successive equal-length edges turned by the same angle. Its connected orbit is a regular polygon. We may hence assume there are exactly two values \(0<\alpha<\beta\). There are then exactly \(h+1\) global lengths. Let 0 denote \(\alpha\) and 1 denote \(\beta\) in the cyclic turn word of the diameter star.

## Three successive turns

The sum of four successive unit star edges with apex angles \(a,b,c\) has squared magnitude
\[
 F(a,b,c)=A(a)^2+A(c)^2+
          2 A(a)A(c)\cos\bigl(b+(a+c)/2\bigr).
\]
Indeed the first two edges sum to \(1-e^{-ia}\) after rotation and the last two sum to \(e^{-i(a+b)}(1-e^{-ic})\). Four star steps give boundary step \(-2\), because \(4h\equiv-2\pmod m\). Consequently the values of \(F\) for all length-three factors of the cyclic word have cardinality at most two. The expression is invariant under interchanging \(a,c\).

Suppose first \(\beta\le\pi/5\). On the box \([\alpha,\beta]^3\), \(F\) decreases strictly with its middle variable and
\[
 \partial_a F=2\sin a+2A(c)\cos(a+b+c/2),\qquad
 \partial_b F=-2A(a)A(c)\sin(b+(a+c)/2).
\]
Here \(\cos(a+b+c/2)\ge0\), while
\(\cos(a/2)\ge\cos(\pi/10)>2\sin(\pi/10)\ge A(c)\).
Therefore \(\partial_a F+\partial_b F>0\). For each fixed endpoint \(c\), this proves \(F(\beta,\beta,c)>F(\alpha,\alpha,c)\): raising one endpoint from small to large more than compensates for raising the middle from small to large. Combining with the strict middle monotonicity, the six length-three word types up to reversal give six distinct lengths. In particular the cyclic word can use at most two such reversal types.

A mixed word containing 000 also contains 001 at the end of a run of at least three zeros. The next bit after this 1 yields 010 or 011, a third reversal type. The same argument with the symbols exchanged rules out 111. Thus every run has length one or two. The types 001/100 and 101 distinguish the occurrence of a zero run of length two and one, respectively. The types 011/110 and 010 distinguish one runs of length two and one. At most two types total force all zero runs to have one common length and all one runs to have one common length. The cyclic word repeats a block of length 2, 3 or 4. Since \(m\) is odd the only possibility is a repetition of a length-three block, and \(3\mid m\).

Suppose instead \(\beta>\pi/5\). There are at most four large angles since their total is \(\pi\). Also \(\alpha<\pi/m<\pi/20\), which gives \(\beta>4\alpha\) and
\[
 A(\beta)>A(4\alpha)>3A(\alpha),
\]
by \(\sin(2\alpha)/\sin(\alpha/2)=4\cos(\alpha/2)\cos\alpha>3\).
There is a zero run of length at least three, as \(m\ge21\). Factors 000 and 001 therefore both occur, followed at this transition by 010 or 011. A factor with one large and one small endpoint has magnitude \(\sqrt F\ge A(\beta)-A(\alpha)>2A(\alpha)>\sqrt{F(000)}\) by the reverse triangle inequality. If 010 occurs its equal small endpoints give \(\sqrt F=2A(\alpha)\cos((\alpha+\beta)/2)<\sqrt{F(000)}\), since \(\alpha+\beta<\pi\). If 011 occurs, at least two large angles occur globally so \(2\beta<\pi\); between 001 and 011 the middle-angle cosine decreases strictly and gives different lengths, each greater than that of 000. In both cases there would be at least three values, a contradiction.

## Excluding the odd period-three exception

Write \(m=3t\); \(t\ge7\). Three-step advancement in the unit star with a period-three turn word acts by an orientation-preserving isometry. This follows by matching a starting directed edge and using the repeated turns to determine every subsequent edge. Its orbit on each of the three index classes has length \(t\), so it is a rotation of order \(t\). In boundary indexing its step is \(3h\); as \(\gcd(h,m)=1\), some power gives a rotation taking each \(p_i\) to \(p_{i+3}\). Write \(O\) for its center and \(R_i=|p_i-O|\). These radii are nonzero and periodic with period three.

If the radii are all equal, all sites are on one circle and the diameter cycle forces a regular polygon: from each vertex the two distinct neighbors at the common fixed chord length are the two rotations through a fixed angle of opposite signs. The set is invariant under that rotation, and the connected cycle makes it one full finite orbit.

Otherwise the step-three and step-six chord lengths are each positive constant multiples of \(R_i\), with constants \(2|\sin(\theta/2)|,2|\sin\theta|\) for the fixed step-three rotation angle \(\theta\). Each of these two step layers has at least two distinct values and at most the two allowed values. Therefore each has exactly two, and \(E_3=E_6\) is the same nonempty proper period-three set of indices, those of larger radius. But iterating \(E_k\cup(E_k-1)\subseteq E_{k+1}\) gives \(E_3+\{0,-1,-2\}\subseteq E_6\). Every nonempty set of residues periodic modulo three meets all index classes after those three shifts. This contradicts \(E_6\ne\mathbb Z/m\). No nonconstant word remains.

The short chain and turn-number arguments generalize ingredients of Alon Amit's specific 13-cycle treatment; the four-edge comparison, periodicity and propagation above avoid a per-order enumeration. This result alone does not handle point sets with fewer diameter-cycle vertices, or establish the original bound for every arrangement. [Amit, *The maximum cardinality of a planar seven-distance set*, Lemma 4](https://hub.valency.io/works/W_mgmafwmq)
