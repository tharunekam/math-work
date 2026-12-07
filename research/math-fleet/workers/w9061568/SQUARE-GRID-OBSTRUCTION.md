# An elementary forbidden square grid for the four-point line problem

A straight-line arrangement in the real projective plane with at most four lines through a point cannot contain a five-row, five-column square grid with both sets of consecutive diagonal triples. This is a finite incidence obstruction. The proof uses projective coordinates and the fact that a line meets a nonsingular hyperbola in at most two points.

## Incidence assumptions

Let $H_0,\ldots,H_4$ and $C_0,\ldots,C_4$ be ten distinct row and column lines, with marked points $P_{j,i}=H_j\cap C_i$. Along each row and along each column, require its five marked points to be distinct. For each $0\le j,i\le2$, require these two triples to be collinear:
$$
 (P_{j,i},P_{j+1,i+1},P_{j+2,i+2}),\qquad
 (P_{j,i+2},P_{j+1,i+1},P_{j+2,i}).
$$
The two square-grid diagonal families furnish exactly these collinearities. An actual locally modeled patch in the chamber arrangement supplies distinct marks by the straight-line and nonwrapping arguments in [MELCHIOR-GAP.md](MELCHIOR-GAP.md).

## How three rows force a projectivity

Take any three consecutive rows. A fourth row adjoins them on at least one side. Order the three rows as $A,Q,B$, reversing their initial order if needed so that the fourth row $U$ adjoins $A$. Thus their order is $U,A,Q,B$. Both diagonal conditions survive this reversal.

Suppose $A,Q,B$ are nonconcurrent. Make the middle line $Q$ the line at infinity. The other two rows now meet in a finite point; choose axes so that $A$ is the horizontal axis and $B$ is the vertical axis. Write $A_i=(a_i,0)$ and $B_i=(0,b_i)$ for the intersections with $C_i$. These coordinates are finite and nonzero: an infinite marked point would coincide with $Q_i$ on $C_i$, and a zero coordinate would equate the two axis intersections on this column. The direction marked by $Q_i$ is exactly the direction of $C_i$, whose slope is $-b_i/a_i$.

For $i=0,1,2$, the two prescribed diagonals through $Q_{i+1}$ and the middle column have the same slope. Therefore
$$
 \frac{b_{i+2}}{a_i}=\frac{b_{i+1}}{a_{i+1}}=\frac{b_i}{a_{i+2}},
 \qquad a_{i+2}b_{i+2}=a_i b_i .
$$
Write $q_i=a_{i+2}/a_i$. For $i=0,1$ the same identities at $i+1$ and then at $i$ give
$$
 q_{i+1}
 =\frac{b_{i+1}a_{i+2}}{b_{i+2}a_{i+1}}
 =\frac{a_{i+2}}{a_i}=q_i.
$$
Thus $q=q_0=q_1=q_2\ne0$. The affine transformation $T(x,y)=(qx,y/q)$ sends $A_i$ to $A_{i+2}$, $B_i$ to $B_{i+2}$, and $C_i=A_iB_i$ to $C_{i+2}$ for $i=0,1,2$. Its projective extension sends the corresponding directions to one another.

## The fourth row contradicts nonconcurrence

Write $U_i=U\cap C_i$, and denote by $\ell(A_i,C_j)$ the affine line through $A_i$ parallel to $C_j$. Collinearity along the diagonals through the marked points on $U,A,Q$ gives four descriptions:
$$
 \begin{aligned}
 U_0&=C_0\cap\ell(A_1,C_2),&
 U_2&=C_2\cap\ell(A_3,C_4),\\
 U_2&=C_2\cap\ell(A_1,C_0),&
 U_4&=C_4\cap\ell(A_3,C_2).
 \end{aligned}
$$
Each intersection here is between distinct lines. In the first one, for example, the second line contains $A_1$ but $C_0$ meets $A$ at $A_0\ne A_1$. In each case the marked point is finite, since $U_i\ne Q_i$ on the same column. Applying $T$ to the two lines determining $U_0$ and to the two lines in the second description of $U_2$ yields
$$
 T(U_0)=U_2,\qquad T(U_2)=U_4 .
$$
Neither coordinate of $U_0$ vanishes: it is distinct from $A_0$ and $B_0$ on $C_0$. The function $xy$ is invariant under $T$, so the three distinct collinear points $U_0,U_2,U_4$ lie on $xy=h$ for the same $h\ne0$. A vertical line meets this hyperbola in at most one point. On another line $y=mx+d$, the equation is $mx^2+dx-h=0$, a nonzero polynomial of degree at most two. Equivalently, for $U_0=(x,y)$ the affine three-point determinant of $U_0,TU_0,T^2U_0$, multiplied by $q^2$, is $xy(q-1)^3(q+1)$. The factors are nonzero since $A_0,A_2,A_4$ are distinct. This contradiction proves that **every three consecutive rows are concurrent**. Consecutive triples share two distinct row lines, so their concurrency point is identical. All five rows meet at that point, violating the four-line cap.

The obstruction replaces the triangular-grid cubic lemma in the strict Melchior-gap argument. The chamber counting and the passage from a flat patch to marked straight lines are separate geometric steps. This note gives a mathematical proof of the finite obstruction.

## Projective rigidity of the marked grid

The concurrency argument uses the four-line cap only in its final sentence. Without that cap it shows all five row lines are concurrent; interchanging rows and columns also shows all five column lines are concurrent. The two pencil points differ, since otherwise every marked intersection would be that same point. Their joining line is not a marked row or column, by distinctness of the marked points along each line. Sending the joining line to infinity and using the two resulting independent parallel directions as affine axes gives marked points of the form $(a_i,b_j)$. The coordinate sequences have no repetitions.

Put $d_i=a_{i+1}-a_i$ and $e_j=b_{j+1}-b_j$. All these differences are nonzero. The positive diagonals give $d_{i+1}/d_i=e_{j+1}/e_j$ for every $i,j=0,1,2$, so all these ratios equal a single scalar $r$. The opposite diagonals give $d_i/d_{i+1}=e_{j+1}/e_j$, hence $r^2=1$. The value $r=-1$ would give $a_{i+2}=a_i$. Thus $r=1$ and both sequences are arithmetic progressions. A final affine rescaling and translation gives exactly the usual evenly spaced five-by-five grid. The same proof applies to larger rectangular grids with at least five rows and columns by overlapping five-by-five windows. This classification is an elementary consequence of the specified incidences; no priority claim is intended.

## Independent rectangular obstruction

Let an arrangement of distinct straight lines in the real projective plane have at most four lines through any point. It cannot contain the following marked incidence pattern. Take four distinct indexed row lines and nine distinct indexed column lines. Write $P_{j,i}$ for their intersection, $0\le j\le3$, $0\le i\le8$. Require the nine points along each marked row to be distinct, and the four points along each marked column to be distinct. For each $j=0,1$ and $i=0,\ldots,6$, require the two diagonals
$$
 (P_{j,i},P_{j+1,i+1},P_{j+2,i+2}),\qquad
 (P_{j,i+2},P_{j+1,i+1},P_{j+2,i})
$$
to be collinear. The proof uses only these incidences. A square tiling drawn with both diagonals in the regular chamber argument furnishes these marks in a fixed finite patch. The direction and nonwrapping checks in [MELCHIOR-GAP.md](MELCHIOR-GAP.md) ensure distinctness.

### Three concurrent rows

Consider either consecutive triple of rows. If it is concurrent, choose projective coordinates in which the three lines are $y=0,1,2$ in their indicated order. Such coordinates exist since projectivities fixing the concurrence act on its pencil through every projectivity of the pencil. Explicitly the space of linear forms vanishing at the concurrence is two-dimensional. A change of basis in this space realizes the unique pencil projectivity taking the three ordered lines to their prescribed targets. Choose a third independent coordinate. The line at infinity is a different pencil member, so its only point on the marked rows is their concurrence. No marked column passes through the concurrence, since on that column the marked row intersections are distinct.

Write the three affine abscissae in column $i$ as $a_i,b_i,c_i$. Along any straight line cutting these equally spaced horizontal rows the middle abscissa is the average of the outer two. The two marked diagonals and the intervening column therefore give
$$
 a_i+c_{i+2}=2b_{i+1}=a_{i+1}+c_{i+1}=a_{i+2}+c_i .
$$
Consequently $c_{i+2}-a_{i+2}=c_i-a_i$. The five columns of even index all have the same displacement from the first row to the third and hence meet at one point at infinity. This contradicts the four-line cap.

### Three nonconcurrent rows

We may now assume both consecutive triples are nonconcurrent. For the first triple choose homogeneous coordinates in which its three row lines are the coordinate axes, in order. Their intersections with column $i$ have representatives
$$
 P_i=(0,1,a_i),\qquad Q_i=(b_i,0,1),\qquad R_i=(1,c_i,0)
$$
with $a_i,b_i,c_i\ne0$. A zero coordinate would place a grid entry at the intersection of two marked rows, identifying two distinct entries on its column. The coordinates $a_i$ along the first row are pairwise distinct.

The determinant of $P_i,Q_j,R_k$ is $1+a_i b_j c_k$. For each $i=0,\ldots,6$, the two marked diagonals and column $i+1$ give
$$
 a_i c_{i+2}=a_{i+1}c_{i+1}=a_{i+2}c_i .
$$
Therefore $r=c_i/a_i$ is constant and nonzero on even indices. The dual column point is $[1/b_i:a_i:-1]=[-a_ic_i:a_i:-1]$. The five even-indexed dual columns lie on the nonsingular conic
$$
 XZ-rY^2=0.
$$
In the same dual coordinates the first and third row points $[1:0:0]$ and $[0:0:1]$ belong to the conic, while the middle row point $[0:1:0]$ does not.

These five points uniquely determine this conic even as the zero set of an arbitrary nonzero homogeneous quadratic. To see this without an intersection theorem, let
$$
 q=A X^2+B XY+C XZ+D Y^2+E YZ+F Z^2.
$$
Substitution of $(-rt^2,t,-1)$ gives $Ar^2t^4-Brt^3+(Cr+D)t^2-Et+F$. This polynomial vanishes at each of the five distinct even-indexed $t=a_i$. It has degree at most four, so all its coefficients vanish. As $r\ne0$, $q$ is a scalar multiple of $XZ-rY^2$.

Repeat the argument with rows $1,2,3$. After transporting its homogeneous quadratic back to the first dual frame, it vanishes on the identical five even-indexed dual columns; it is nonzero since an invertible change of coordinates preserves nonzero forms. Uniqueness forces the two conics to coincide. The dual point of row $1$ is outside the first conic, as its middle row, and on the second conic, as its first row. This is a contradiction.

