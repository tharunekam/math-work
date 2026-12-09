# A 15-cycle diameter graph with at most eight distances contains five concyclic vertices

Here all points are distinct Euclidean plane points. Consider only the 15 diameter endpoints. They are strictly convex. Number them counterclockwise by $p_i$, indices modulo 15. All diameters are scaled to one. This proof adapts the 13-cycle argument of Alon Amit and Claude, *The largest planar seven-distance sets*, Lemma 11, with an additional rotationally symmetric case at length 15. The original detailed derivation of the local chord formulas and their inequalities is available at https://hexagonmath.org/pdf/2610.00534v2#page=9 .

## Chord ranks and local angles

After deleting the endpoints of any diameter, the remaining 13-cycle vertices form a path whose every edge crosses that diameter. The two sides thus have 6 and 7 vertices. Hence the diameters from $p_i$ go to $p_{i+7}$ and $p_{i+8}$. The perpendicular bisector of the side from $p_j$ to $p_{j+1}$ cuts the polygon from that side's midpoint to $p_{j+8}$. The intermediate vertices in the boundary order on either side of this cut lie strictly on the indicated side of the bisector. Therefore the seven chords from $p_i$ to $p_{i+s}$ strictly increase for $s=1,\ldots,7$. The global palette has at most eight values. For any fixed $s$, the length of any step-$s$ chord thus has at most two possibilities.

Set $\gamma_i=\angle(p_{i+7},p_i,p_{i+8})$, so $0<\gamma_i<\pi/3$ and the opposite polygon side has length $s(\gamma_i)=2\sin(\gamma_i/2)$. Write $w_i=p_{i+7}-p_i$. Then $w_{i+8}=-e^{i\gamma_i}w_i$. The oriented side direction of $p_jp_{j+1}$ is $i e^{i\gamma_{j+8}/2}w_{j+8}$, with the initial factor denoting the imaginary unit. Taking the ratio of consecutive directions gives the exterior angle at $p_j$ as
$$\varepsilon_j=\gamma_j+(\gamma_{j+7}+\gamma_{j+8})/2.$$
The expression lies between zero and $\pi$; hence equality of direction angles modulo $2\pi$ gives ordinary equality. Summing gives $\sum\gamma_j=\pi$. Equal apex angles give a regular polygon. Otherwise they take exactly two values $a<b$. Read them cyclically in steps of eight around the index group.

For two consecutive angles $A,B$ the opposite step-six chord has squared length
$$f(A,B)=1-8\sin(A/2)\sin(B/2)\cos((A+B)/2).$$
Indeed $3\cdot7=6\pmod {15}$; the corresponding three successive diameter vectors have sum with squared norm $|1-e^{-iA}+e^{-i(A+B)}|^2$. For three consecutive angles $A,B,C$ the step-two chord has squared length
$$F(A,B,C)=s(A)^2+s(C)^2+2s(A)s(C)\cos(B+(A+C)/2).$$
This follows by summing adjacent polygon sides at the exterior angle above. Both functions take at most two values on the consecutive words that occur.

## Binary words

The pairs $aa$ and $bb$ cannot both occur. If both occur, each symbol occurs at least twice and $2a+b<\pi$, $a+2b<\pi$ by the positive angle sum. The product-to-sum identity gives $f(a,a)>f(a,b)>f(b,b)$: the first comparison has the sign of $\sin(b+a/2)-\sin(3a/2)$ and the second that of $\sin(3b/2)-\sin(a+b/2)$. In each comparison the larger sine argument is larger and the two positive arguments sum to less than $\pi$. Since the cycle is odd, one of the two equal-symbol pairs occurs. Thus the minority symbol is isolated.

For use with the triple formula, $F(A,B,A)=4s(A)^2\cos^2((A+B)/2)$. Also $F$ strictly increases in either outer variable when $A+C<\pi$ and $B+(A+C)/2\le\pi/2$. Differentiation in $C$ bounds its derivative below by $s(C)(2\cos(C/2)-2\sin(A/2))>0$. The claim in $A$ follows by symmetry.

If $b$ is isolated, there are at least eight $a$ symbols. The triples $aba$ and $aab$ occur. If an $a$-run has length one or at least three, then $bab$ or $aaa$ also occurs, respectively. The required strict chain is
$$F(a,b,a)<F(a,a,a)<F(a,a,b)<F(b,a,b),$$
where the last comparison is needed only when at least two $b$ symbols occur. For the middle comparison use $3a+b<\pi$ from the angle sum; for the last use $2a+2b<\pi$. The first comparison follows from the equal-outer-variable formula. Thus if either additional triple occurs, the step-two chords take at least three lengths.

If $a$ is isolated there are at least eight $b$ symbols, so $b<\pi/8$. The triples $bab$ and $bba$ occur; a $b$-run of length one or at least three also gives $aba$ or $bbb$. Now
$$F(a,b,a)<F(b,b,a)<F(b,b,b)<F(b,a,b).$$
The first two follow from outer monotonicity since $2b<\pi/2$. The last follows from the equal-outer-variable formula. Again three values would occur.

In either case the only remaining two-symbol cyclic word consists of five copies of a block of length three with one minority symbol. Consequently $\gamma$ has period three in the ordinary hull indexing as well, since eight is a unit modulo fifteen and its third multiple generates the same subgroup as three. Side lengths and exterior angles have period three. A single orientation-preserving isometry sends every $p_j$ to $p_{j+3}$: map the first oriented side to side three, then use the common turn angles and lengths inductively. Its fifth power fixes the polygon pointwise; it is a nonidentity rotation of order five. The orbit of any vertex consists of five concyclic vertices. The equal-angle case already gave the regular 15-gon. This finishes the claim.
