# No projective plane can contain short weight 34 or more

In the regular ternary model on 2,187 points, the short weight in any projective plane \(K=\operatorname{PG}(2,3)\) is at most **33**. This strengthens the previous [flat-weight upper bound 36](../WEIGHTED-CAP-SECTIONS.md). The proof uses the 109 vector hosts and the ternary cap hypotheses. It does not assume transitivity of any marked host or short direction. In formulas \(K\) also denotes the vector three-space underlying this projective plane.

## Four short points and the hosts missing them

First, any two short weights sum to at most 21. To check this for a pair of positive weights \(w_1,w_2\), put \(v=w_1+w_2\). The remaining weights sum to \(108-v\), so at least \(v+2\) of the 112 shorts have weight zero. Each of the two points misses exactly \(108-9w_i\) of the other shorts as neighbors. A zero-weight point sharing a host with both lies with both in its unique host; at most two zero-weight points can do so. Hence \(v+2\le218-9v\). The case including a zero weight follows from the individual upper bound 12. Summing the pair inequalities shows that any three short weights have total at most 31.

We need therefore consider only a quadrangle \(U\) of four short points in \(K\). If \(K\) is a selected host, its four incidences give three beyond the first; every other host hits \(U\) at most once. If \(K\) is not selected, no selected host contains three members of \(U\). At most one of the two opposite pairs in each of the three quadrangle matchings can be hosted: their secants intersect at a nonshort point, which belongs to a unique vector host. Thus there are at most three extra incidences over the number of hosts meeting \(U\) in this case as well. [Opposite-secant lemma](../support31/OPPOSITE-SECANT-BOUND.md)

Let \(W\) be the weight on \(U\). Its total host incidences are \(4+3W\le109+3\), so \(W\le36\). Suppose \(W=36-d\) for \(d\in\{0,1,2\}\). Call a host exceptional if it misses \(U\). There are at most \(3d\) exceptional hosts since the nonexceptional hosts have \(112-3d\) incidences with \(U\) and at most three beyond their first ones. Outside \(K\) there is weight \(72+d\).

## Fibres seen from the plane

Choose a complement \(Y\) to \(K\), so \(V=K\oplus Y\) with \(\dim Y=4\). Over each \(y\in\operatorname{PG}(Y)\), fix a representative and write the 27 projective lifts uniquely as \((k,y)\) for \(k\in K\). Denote their total short weight by \(F_y\).

A nonexceptional host has at least one of its four shorts in \(K\). If its intersection with \(K\) has vector dimension one, each fibre it meets contains three lifts from the host, of which at most one is short: the fibre is an affine line with its short point at projective infinity. In dimension two it contributes nine lifts and at most three shorts. In dimension three it has no exterior lifts. In sum, each nonexceptional host contributes at least three incidences per short incidence in every exterior fibre.

An outside positive short of weight \(w\) belongs to at most four nonexceptional hosts, since each gives a different neighbor in \(U\). It therefore occurs in at least \(3(w-1)\) exceptional hosts. For an exceptional host \(H\) projecting onto \(y\), let \(i_H,s_H\) be its total and its short incidence count in that fibre. Summing all incidences in the fibre gives \(27+3F_y\). If \(E=\sum_{w>0}(w-1)\) there, the total short incidences are at least \(4F_y-E\), and \(3E\le\sum_H s_H\). Subtraction of the exceptional contributions and the preceding three-to-one bound give
\[
 9F_y\le27+\sum_{H\ {\rm exceptional\ over}\ y}(4s_H-i_H).
\]
In dimension-zero intersection with \(K\) the summand is at most three (\(i=1,s\le1\)). In dimension one the bound is five (\(i=3,s\le2\)).

## The three exterior hyperplane pencils

Choose coordinates in \(K\) giving \(U=[e_1],[e_2],[e_3],[1,1,1]\). Up to scale, the nonzero forms \(\lambda\) on \(K\) whose kernels miss \(U\) have coefficients
\[
 (1,1,-1),\quad(1,-1,1),\quad(-1,1,1).
\]
They are independent over \(\mathbb F_3\). Their three projective kernels are exactly the exterior lines; their union comprises all nine nonshort points of \(K\).

For each such \(\lambda\) the 81 extensions of its projective kernel to ambient hyperplanes are the kernels of \(\lambda(k)+f(y)\), \(f\in Y^*\). Every contained host is exceptional. Each outside positive occurs in 27 of these hyperplanes. The [hyperplane weight identity](../CAP-SECTIONS.md) \(W_H=24+3A_H\), with \(A_H\) the number of contained hosts, gives \(\sum_f A_H=9d\). An exceptional host meeting \(K\) in vector dimension \(e\) occurs in \(3^{1+e}\) extensions precisely when \(\lambda\) annihilates \(H\cap K\). Otherwise it occurs in zero.

Write \(h_0\) for the number of exceptional hosts disjoint from \(K\). A dimension-two intersection is impossible here: it would be a full line of nonshort points, hence one of the three exterior lines, and would contribute 27 to a pencil total at most 18. Thus all other exceptional hosts meet \(K\) at single nonshort points. For each exterior kernel exactly \((3d-h_0)/3\) such points are incident with it, counting hosts. In particular \(h_0\in\{0,3,6\}\) and \(h_0\le3d\). The fibre bound above now gives \(F_y\le6\) everywhere, and \(F_y\le3\) outside all exceptional projections.

Fix a quotient direction \(y\). For a chosen exterior \(\lambda\) let \(N_t\) be the total short weight in its fibre with \(-\lambda(k)=t\). Let \(c_t\) count exceptional hosts through this quotient direction that can be contained in a pencil extension, with multiplicity \(3^e\) for intersection dimension \(e\), according to the forced value \(f(y)=t\). Summing \(W_H=24+3A_H\) over the 27 extensions with each given value at \(y\), and then subtracting, gives
\[
             3(N_t-N_u)=c_t-c_u.
\]
Indeed all positive points outside this fibre contribute equally to the two sums. A compatible exceptional host whose projection misses \(y\) also contributes equally. A compatible one through \(y\) contributes its full \(3^{1+e}\) extensions at its forced value. This proves the formula and in particular \(c_0\equiv c_1\equiv c_2\bmod3\). Consequently the number of dimension-zero exceptional projections containing any \(y\) is divisible by three.

Outside all exceptional projections every positive has weight one and \(F_y\le3\). The equation implies the three counts at each exterior form are equal. If this fibre had three positives, their three vertical coordinates would sum to zero under each of the three independent forms and hence in \(K\). Their common quotient coordinate also sums to zero in characteristic three, giving three collinear shorts. Thus every such fibre has weight zero. Whenever \(y\) is outside all dimension-zero projections the formula additionally gives
\[
 F_y\equiv\#\{\text{dimension-one exceptional hosts over }y
              \text{ whose centre point lies in }\ker\lambda\}\pmod 3 .
\]
This follows by summing the common value of \(N_t-c_t/3\).

## The exceptional projections

**No dimension-zero projections.** For \(d=0\) all exterior weight vanishes. Otherwise any positive fibre must meet an exceptional projected line. Its point in \(K\) lies on some exterior kernel, for which the last congruence has value either one or two, since there are only \(d\le2\) eligible hosts for that kernel. The residue is nonzero for *every* exterior form. Fix one exterior form: all positive fibres therefore lie on at most \(d\) projective lines of \(Y\), altogether at most eight points. Their weight is at most \(8\cdot6=48<72+d\).

**Three dimension-zero projections.** They are the same projective plane \(P\) in \(Y\), since every direction belongs to zero or all three. Outside \(P\), the congruence now has at most \(d-1\le1\) eligible projected line for each exterior form. If \(d=1\) all positive weight lies over \(P\). If \(d=2\) every other positive fibre must lie on the one line for each exterior form, by the preceding nonzero-residue argument. It suffices to use one of these lines; it contributes at most three directions outside \(P\). Thus the weight outside the vector hyperplane \(K+P\) is at most 18, contradicting its [required minimum 33](../WEIGHTED-CAP-SECTIONS.md).

**Six dimension-zero projections.** This requires \(d=2\); all exceptional hosts miss \(K\). Regard the six projected planes as six columns in the four-dimensional dual space of \(Y\), with repetitions. Every linear form on these six columns has a multiple of three zeros, by the projection divisibility. Its nonzero entries also occur a multiple of three times. Thus the row code is totally isotropic for the ordinary dot product on \(\mathbb F_3^6\). Its rank is at most two: rank three would make the form split, of determinant square class \((-1)^3=-1\), whereas its determinant is one. For instance a three-dimensional totally isotropic space would admit a basis completing its Gram matrix to \(\left(\begin{smallmatrix}0&I\\I&D\end{smallmatrix}\right)\), whose determinant is \(-1\). In rank at most two each distinct projective column is isolated by a hyperplane in the column space. Its multiplicity is therefore divisible by three.

If all six projected planes coincide, all positive weight lies in their preimage, a forbidden hyperplane. The other possibility is two distinct quotient planes \(P,P'\), each of multiplicity three. On \(P\setminus P'\) the three graph lifts for the first triple are linear maps \(g_i:P\to K\), evaluated at the chosen quotient representative. For each exterior form their three scalar values are all equal or all distinct by \(c_0\equiv c_1\equiv c_2\). In either case their sum is zero. Independence of the three exterior forms gives \(g_1(y)+g_2(y)+g_3(y)=0\) on these directions, hence on \(P\), since the complement of a projective line spans the plane.

Set \(g=g_2-g_1\). At a fixed \(y\in P\setminus P'\) the vertical lifts differ by \(0,\pm g(y)\). If \(\lambda(g(y))=0\), the counts \(c_t\) are \(3,0,0\) up to order, giving \(F_y=1\bmod3\). Otherwise they are \(1,1,1\), giving \(F_y=0\bmod3\). These residues follow directly from \(3N_t-c_t=\text{constant}\) and \(\sum c_t=3\). Thus \(g(y)\) is zero or lies projectively in \(U\): in the nonzero case none of the three exterior forms can vanish on it.

A map \(g\) of rank three sends the nine projective directions outside \(P\cap P'\) to nine distinct points. A map of rank two also cannot send them into \(U\cup\{0\}\). Choose the affine representatives of those nine directions as \(v+(P\cap P')\) in the vector three-space \(P\). If the kernel of \(g\) lies in the vector two-space \(P\cap P'\), their images are the three distinct points of an affine line avoiding zero in the rank-two image. Projectively these are three distinct collinear points. If the kernel lies outside that two-space, their images fill the rank-two image, again covering at least three projective points on a line. Both alternatives contradict the cap condition. Hence \(g\) has rank at most one. But the graphs of \(g_1\) and \(g_2\) would then share a vector subspace of dimension at least two, impossible for distinct selected hosts. This finishes the last case and proves \(W(K)\le33\).

The [extension at plane weight 33](PLANE-WEIGHT-32.md) improves the conclusion further. The [independent Python audit](verify-plane-weight-33.py) checks 820 divisible dual multisets, all 19,683 endomorphisms and balanced cap triples; [exact output](plane-weight-33-receipt.json).
