# Seven equally turning diameter-path vertices with ten nondiameter pins

Suppose eighteen planar sites with no three collinear determine eight positive distances. They cannot contain seven successive unit-diameter path vertices with a constant signed turn $\theta=\pi-a$, $0<a<\pi/9$, if at least ten of the other sites have only nondiameter spokes to these seven vertices. Up to reflection and similarity the anchors are $p_j=e^{ij\theta}$, $0\le j\le6$, on the unit circle. A pin means an additional site having only nondiameter spokes to this sample.

## Six distinct old chord steps

Write $v=2\cos\theta=-2\cos a$ and $C_t=2-2\cos(t\theta)$ for $1\le t\le6$. The $C_t$ are polynomials in $v$ by the Chebyshev recurrence. The one-step length squared $C_1$ is the global diameter squared. First suppose all six $C_t$ are distinct. A noncentral pin has seven spokes among $C_2,\ldots,C_6$ and at most two fresh squared lengths. Each fresh length occurs at at most two anchors, so at least three distinct anchors have old spokes. Our purpose here is to bound pins lying neither on the circle nor at its center.

The [exact verifier](seven_diameter_pins.py) ranges over all $\binom73\cdot5^3=4,375$ choices of three anchors $i<j<k$ and their ordered squared distances $f,g,h\in\{C_2,\ldots,C_6\}$. Repetitions among $f,g,h$ are allowed. Set $A=C_{j-i},B=C_{k-i},D=C_{k-j}$. The Gram determinant of vectors from anchor $i$ to anchors $j,k$ and the pin must vanish. Twice this Gram matrix has diagonal $2A,2B,2f$ and upper off-diagonals $A+B-D,A+f-g,B+f-h$. Call its integer polynomial determinant $G(v)$.

For any pin of radius $r$, its spoke squares $L_m$ have the form $1+r^2+b\cos(m\theta)+c\sin(m\theta)$. Thus
\[
 L_{m+3}=(v+1)(L_{m+2}-L_{m+1})+L_m.
\]
Construct the three-component polynomial rows $M_m$ from this recurrence with initial standard rows $M_0,M_1,M_2$. Then $L_m=M_m(L_0,L_1,L_2)^\top$. The determinant $d=\det(M_i,M_j,M_k)$ is nonzero at every realization: the evaluation of $1,\cos(m\theta),\sin(m\theta)$ on any three distinct circle points is invertible by their noncollinearity. Cramer's rule interpolates every $L_m=N_m/d$. Explicitly $N_m$ is the sum of $f,g,h$ multiplied respectively by the determinant of $(M_i,M_j,M_k)$ with its first, second, or third row replaced by $M_m$.

The constant term of the spoke sequence is
\[
       k=1+r^2=(L_0+L_2-vL_1)/(2-v).
\]
An off-circle candidate must have $Q=d\,[N_0+N_2-vN_1-2d(2-v)]\ne0$. An identically zero $Q$ therefore excludes the assignment. In all other cases the verifier asserts $G$ is a nonzero polynomial. It takes the squarefree part and removes only its gcd with $Q$. Count roots in $[-2,-15/8]$, which contains the physical range: $\cos a>1-a^2/2>15/16$ from $a<\pi/9$ and $\pi^2<10$.

For any three unprescribed anchor indices, either two of their $L_m$ agree or at least one equals an allowed old length: only two fresh lengths are available. The product of the three pair differences and the fifteen old-hit differences must therefore vanish. Using their numerators over the nonzero $d$, take the gcd with each such product. For each irreducible final factor $H\in\mathbb Q[v]$ meeting the stated real interval, invert $d$ modulo $H$ and record the seven components $L_m=N_m/d$ in the field $\mathbb Q[v]/H$. At a real root of $H$ these determine the pin uniquely because any three distinct anchor locations are noncollinear. Equality of two recorded field tuples gives equality at the actual root, so their number bounds the number of possible noncentral off-circle pins sharing that root.

There are 74 possible factors. For all but $H=v^4-4v^2+1$ there are at most four tuples. The exceptional factor has seven tuples. Remove any containing $C_1$ and any with all $L_m$ constant in $m$, since a pin cannot realize the diameter and only the center is equidistant to three anchors. Six candidates remain. Their allowed fresh palettes must be shared. For each pair with tuples $L,L'$ and respective constants $k,k'$, put $b_0=k-L_0,b_1=k-L_1$ and $c_0=k'-L'_0,c_1=k'-L'_1$. These are twice the pin projections onto the unit directions $p_0,p_1$. The squared distance between these two pins is
\[
 k+k'-2-
 \frac{2(b_0c_0+b_1c_1)-v(b_0c_1+b_1c_0)}{4-v^2}.
\]
The identity follows by inverting the $2\times2$ Gram matrix of $p_0,p_1$. For each distinct candidate pair, its fourteen spokes and this mutual separation together use more than two field elements outside the six old values. Their distinct residues modulo $H$ remain distinct at any root of this irreducible rational polynomial. Thus even a pair is impossible for the exceptional factor. The [receipt](seven_diameter_pins.txt) bounds the number of compatible noncentral off-circle pins by four on every factor. Ten nondiameter pins would put at least five more sites on the sample circle after allowing a single center. Twelve circle sites contradict the [populated-circle bound](../concurrent_review/populated_circle.md) at $d=8,n=18$.

## Colliding old steps

A collision of distinct step indices from one through six makes the rotation order $h$ at most eleven and at least seven (the anchors are distinct). Seven sample sites realize all grid differences since $7>h/2$. Even order would realize the circumdiameter and would prohibit two distinct diameter neighbors at a path interior vertex. For an odd order $h$ a step below $\pi$ is at most $\pi-\pi/h$, so $a\ge\pi/h$. The hypothesis $a<\pi/9$ leaves only $h=11$.

For the eleven-grid the verifier repeats the [three-old-hit trilateration argument](thirteen_grid_pins.md) with $p=100057$, $w=12770$ of exact order eleven, all $\binom{11}3$ triples of grid vertices, and all $5^3$ ordered old-chord assignments per triple. All consistent residues are grid vertices. The five old chord residues are distinct and nonzero, and the determinant is invertible for each triple. Hence a nongrid pin has old squared lengths at at most two full-grid vertices, by precisely the same characteristic-zero uniqueness argument as for order thirteen.

The seven anchors realize five old lengths, leaving at most three fresh. At a noncentral nongrid pin, seven distinct anchor spokes would require at least four old hits. Thus two spokes coincide and the pin is on a grid reflection axis. On such an axis a noncentral nongrid pin has at most one *distinct* old length: on the complete odd grid at most one projection is represented at a single vertex; two distinct old values would yield at least three old hits. Consequently there are at most four distinct anchor spokes. Index the anchors by their seven progression indices $0,\ldots,6\pmod{11}$ using the progression step as group generator. The reflection fixing index $q$ sends $j$ to $2q-j$. Only $q=3,8,9$ give at most four distinct anchor projections, by checking the seven values modulo this reflection for each of the eleven indices. Every noncentral nongrid pin therefore lies on one of these three axes. The center also lies on them. The first already contains anchor index three; by general position the union can contain at most five further nongrid sites. At most four unoccupied grid sites remain. Therefore at most nine additional pins exist, contrary to the hypothesis of ten.

## The last unary word on the two-component forest

For $J=K=(0,3)$ and the remaining word `1101101101110` of the [six-plus-seven screen](thirteen_six_seven.md), the two true edge sets are the respective paths $(6,0,7,1,8,2)$ and $(9,3,10,4,11,5,12)$. Along the seven-site path the six diameter vectors make successive equal signed turns: all five apex labels agree and the orientations of the consecutive triples agree in the cyclic hull order. All nine true subangles in the forest carry this same angular label, so $9a<\pi$ by the [augmented crossing angle sum](thirteen_forest_geometry.md). All eleven sites outside the seven-site diameter component have nondiameter spokes to it. The theorem excludes this final word on this hull. No choice of the internal ranks of the other component is required.
