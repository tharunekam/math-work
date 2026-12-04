# Diameter degree at the half-distance threshold

**Theorem.** Let \(S\) be a finite set of distinct real planar sites, no three collinear, with exactly \(d\ge3\) distinct positive distances. Each vertex is incident to at most \(d+1\) diameter edges. If equality occurs at some vertex, then \(|S|\le2d\). In particular, a counterexample of size \(2d+2\) has maximum diameter degree at most \(d\).

Normalize the diameter to 1 and place a vertex \(x\) with \(k\) diametral neighbors at the origin. Its neighbors lie on the unit circle. For any two their distance is at most 1, so their smaller angular difference is at most \(\pi/3\). All the neighbors lie on a common closed arc of that angular length: choose one neighbor's angle 0 and represent each other in \([-\pi/3,\pi/3]\). The difference between their largest and smallest representatives is at most \(2\pi/3<\pi\), so this is their minor angular separation and is at most \(\pi/3\). The distances from one endpoint of this arc's occupied angle range to the other \(k-1\) neighbors strictly increase along the arc. Therefore \(d\ge k-1\).

Assume \(k=d+1\) and write the increasing occupied arguments as \(t_0<\cdots<t_d\). A positive angular difference on this arc determines a unique chord length and conversely. All positive differences must be the \(d\) different numbers \(t_j-t_0\), \(1\le j\le d\). The \(d-1\) differences \(t_j-t_1\), \(2\le j\le d\), are distinct and strictly below \(t_d-t_0\), so in increasing order they are \(t_{j-1}-t_0\). All consecutive gaps in the angles equal the same \(\theta>0\). Since the chord palette already has \(d\) elements, it includes the diameter 1. Its largest chord occurs at the endpoints, hence \(d\theta=\pi/3\). Rotate the configuration so these neighbors occur at \(e^{ij\theta}\), \(0\le j\le d\). The complete global squared palette is
\[
 \{\,2-2\cos(j\theta):1\le j\le d\,\}.
\]

Any other site \(y\) different from the origin and the \(d+1\) listed sites has only \(d\) possible positive distances to the \(d+1\) listed neighbors. A repeat puts it on the perpendicular bisector of a pair indexed by \(u<v\), namely the line through the origin of argument \((u+v)\theta/2\) modulo \(\pi\). An integral multiple \(j\theta\) in this range is impossible since the line already contains the origin and the \(j\)-th neighbor. This leaves only the \(d\) half-step lines of arguments \((s+1/2)\theta\), \(0\le s<d\). They are all distinct. Each can carry at most one extra by general position. Moreover the extra lies on the positive ray towards the arc: writing \(y=r e^{i(s+1/2)\theta}\), a negative \(r\) gives squared distance \(1+r^2-2r\cos((j-s-1/2)\theta)>1\) to the unit neighbors because their angular differences from this ray are within \(\pi/3\).

The first and last half-step lines cannot carry even one extra. By reflection it suffices to prove this for the first. For \(y=r e^{i\theta/2}\), \(r>0\), its \(d\) different squared distances to the listed neighbors increase in the order
\[
 1+r^2-2r\cos((j-1/2)\theta),\qquad j=1,\ldots,d
\]
(the first value corresponds to both endpoints indexed 0 and 1). They must equal the complete sorted global palette in that order. Therefore
\[
 (r^2-1)+2(1-r\cos(\theta/2))\cos(j\theta)
           -2r\sin(\theta/2)\sin(j\theta)=0\qquad(1\le j\le d).
\]
The three distinct unit-circle points at arguments \(\theta,2\theta,3\theta\) are not collinear. The coefficients of this affine functional of \((\cos(j\theta),\sin(j\theta))\) must therefore all vanish. Its sine coefficient is nonzero because \(r>0\) and \(0<\theta/2<\pi\), a contradiction. There are at most \(d-2\) extras, and \(1+(d+1)+(d-2)=2d\).

**Recovery from a diameter-free core.** Suppose now \(|S|=2d+2\), and there is a subset \(B\) of at least \(d+3\) sites which contains no diameter pair and realizes every one of the other \(d-1\) global colors. Normalize two of its distinct sites to 0 and 1 by a similarity. Let \(L_B\) be the field generated over \(\mathbb Q\) by the complex sites in this normalized core and their conjugates. Then all normalized sites of \(S\), and their conjugates, belong to \(L_B\).

Indeed every normalized non-diameter squared distance lies in \(L_B\). Any omitted site \(y\) has at most \(d\) diametral neighbors in all of \(S\) by the theorem. Hence at least three of its distances to distinct sites of \(B\) belong to the known palette. The three core anchors \(a,b,c\) are noncollinear. The difference \(|y-b|^2-|y-a|^2\), and the corresponding difference with \(c\), give two linear equations in \(y,\bar y\) over \(L_B\). Their coefficient determinant \((\bar a-\bar b)(a-c)-(\bar a-\bar c)(a-b)\) is nonzero by noncollinearity. Thus \(y,\bar y\in L_B\). This proves equality of conjugation-closed coordinate fields for the whole set and this core. It requires the core to realize all non-diameter colors; a core with merely at most \(d-1\) colors need not do so. The conclusion does not bound the degree, transcendence degree or multiplicative rank of \(L_B\).
