# Three old-length hits determine a vertex of a regular thirteen-gon

Let $C$ be all vertices of a regular thirteen-gon and $D$ its six positive squared chord lengths. If a point of the real plane has squared distances belonging to $D$ at three distinct vertices of $C$, it is itself a vertex of $C$. The three assigned values may coincide.

Normalize the circumradius to one, write $z=e^{2\pi i/13}$, and represent the pin by its complex coordinate $X$ and its complex conjugate $Y$. For $(u_i,v_i)=(z^{j_i},z^{-j_i})$ its squared distance to vertex $i$ is $(X-u_i)(Y-v_i)$. If the three prescribed squared distances are $f,g,h\in D$, subtracting the second and third equations from the first gives a linear system
\[
 (v_1-v_0)X+(u_1-u_0)Y=f-g,\qquad
 (v_2-v_0)X+(u_2-u_0)Y=f-h.
\]
Its determinant is nonzero for three distinct circle sites. Thus $X,Y$ belong to the localization of $\mathbb Z[z]$ at this determinant.

The [exact verifier](thirteen_grid_pins.py) checks by trial division the prime $104729$ and checks that $2522$ has exact order thirteen there. Sending $z$ to this residue gives a ring homomorphism because the prime does not divide thirteen and the residue is a root of $\Phi_{13}$. The six old squared values remain distinct, and the determinant is invertible for each of the $\binom{13}3=286$ triples, explicitly checked when taking inverses. For every triple and every ordered assignment of its three old squared lengths, solve the two linear equations modulo the prime. The first squared-distance equation implies the other two by construction. Among $286\cdot6^3=61,776$ assignments the [replay](thirteen_grid_pins.txt) finds 2,860 compatible reductions, all grid vertices $(\bar z^j,\bar z^{-j})$.

If a genuine pin reduced to grid vertex $j$, that vertex has the same three actual old squared lengths to the prescribed anchors. Indeed their reductions agree, the zero residue cannot be a positive grid chord, and the six grid chord residues are distinct. The two subtracted equations determine $X,Y$ uniquely in characteristic zero, hence the pin equals the actual vertex $j$. This proves the assertion; it does not assume that all solutions of a nonlinear system lift from the finite field.

Consequently an eighteen-site set determining at most eight positive distances cannot have seven sites on a regular thirteen-grid. Any such seven sites realize all six old values: a subset of size seven in $\mathbb Z/13$ intersects each of its translates. For any further noncentral site, at most two squared values outside $D$ are available, and each can occur at most twice among the seven spokes, since two circles with different centers meet in at most two points. At least three of the seven squared spokes are therefore old, so the further site is on the grid by the first assertion. Counting the possible center gives at most fourteen sites.

## The rank-two unary word on one six-plus-seven forest

In the [complete six-plus-seven screen](thirteen_six_seven.md), take $J=K=(0,3)$ and labels `2202202202220`. Let $a$ be the single observed positive apex angle and $x=\tan(a/2)$. The nine true subangles all equal $a$, so $0<a<\pi/9$. The [word checker](thirteen_grid_word.py) performs every assignment of the internal cosine expressions to their allowed ranks, then takes the gcd across the necessary mixed quartet disjunctions of at most sixteen alternatives. [Output](thirteen_grid_word.txt) shows that three of the four assignments are impossible; the remaining one requires the single irreducible factor
\[
       13x^{12}-286x^{10}+1287x^8-1716x^6+715x^4-78x^2+1=0
\]
in the physical range. This polynomial equals $\Re((1+ix)^{13})$. Therefore $\cos(13a/2)=0$ and $a=\pi/13$, because $0<13a/2<13\pi/18<3\pi/2$. The actual path through hull labels $9,3,10,4,11,5,12$ has diameter edges, degree-two interior sites, and same-signed turns (checked from cyclic order). Its seven vertices advance by the single angular step $\pi-a=12\pi/13$ on a circle up to reflection and similarity. They belong to a regular thirteen-grid, contradicting the seven-site conclusion.

The single word is excluded. This argument leaves the other rank-one word on the same hull graph unresolved.
