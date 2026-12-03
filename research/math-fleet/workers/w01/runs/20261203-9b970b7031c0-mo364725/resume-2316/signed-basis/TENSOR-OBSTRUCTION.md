# Signed generating circuits with bounded partial sums do not imply a unit basis

Let P be the four-row Walsh matrix and Q the weight-three quaternion matrix
shown in verify_tensor.py. Their ordered rows are respectively
((++++),(+-+-),(++--),(+--+)) and
((+--0),(++0+),(+0+-),(0-++)), where each sign means one with that sign.
They satisfy $PP^t=4I, QQ^t=3I$. Their determinant magnitudes are 16 and 9.
The ranks of P modulo 2 and Q modulo 3 are 1 and 2.

More generally let P,Q be square nonsingular signed zero-one matrices of
orders a,b and put
$$
U=P\otimes I_b,\quad V=I_a\otimes Q,\quad
A=[U\ V],\quad C=\binom{V}{-U}.
$$
The tensor factors commute, so $AC=0$. Both matrices have rational rank ab,
and the columns of C give the whole rational kernel of A. If the two
determinants are coprime, the columns of A generate the whole ambient
integer lattice and the columns of C form an integral basis of its kernel.
Indeed the two square block minors of each matrix have absolute values
$|\det P|^b,|\det Q|^a$, which are coprime. The Smith form gives
surjectivity of A and primitivity of the image of C. Primitivity and equality
of rational spans then give equality of integer lattices.

For cell (i,j) of the tensor index set, its C-column gives two expressions for
$p_i\otimes q_j$, one summing red columns and one summing blue columns. Its
red elements are $(i,y)$ for nonzero entries $Q_{yj}$; its blue elements
are $(x,j)$ for nonzero entries $P_{xi}$. On row (x,y) inside the product
of the two supports there is exactly one red and one blue term, with
opposite signs, otherwise none. This proves the bounded-partial-sums
hypothesis for every subset simultaneously. On this support the equations
of A are signed edge differences for the complete bipartite graph on those
red and blue elements after reorienting by C. The graph is connected.
Thus this C-column is a signed circuit, not just a signed dependence.

If p,q are primes, a basis which is independent modulo p and q must take
at most $b\,\operatorname{rank}_p P$ red and at most
$a\,\operatorname{rank}_q Q$ blue columns. Therefore no such basis exists
if the sum of these numbers is less than ab. For the displayed P,Q, the
bounds are 4 and 8 for p=2,q=3; a basis must have 16 columns. Every rational
basis consequently has determinant divisible by 2 or 3. The argument does
not require enumeration of the 16-subsets of 32 columns.

This exact split sequence of free lattices thus fails the unit-basis
conclusion, with a basis of signed circuits satisfying the full partial-sum
hypothesis. In the small example distinct red columns on the same fiber
meet on four rows, which rules out a literal relative simplicial boundary
on these labels. It does not answer the unrestricted simplicial question.
