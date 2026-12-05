# Bounded rational rotations can miss both restricted coordinates on a represented shell

For Sun’s conjecture, an ordered pair of positive absolute coordinates is admissible when its first member belongs to \(\{2^a3^b\}\) and its second to \(\{2^c5^d\}\), with nonnegative exponents. Any two distinct coordinate positions may be chosen. A nonzero integer is called 5-smooth here if all its prime factors belong to \(\{2,3,5\}\). Both admissible sets consist of 5-smooth numbers.

**Theorem.** For every finite set of rational orthogonal four-by-four matrices there are infinitely many distinct squared norms congruent to 7 modulo 8 with the following properties. A primitive integral point on the shell already has one admissible coordinate, and its second coordinate has exactly one prime factor outside \(\{2,5\}\), counted with multiplicity. Each integral image of this point under a listed matrix has at most one positive 5-smooth absolute coordinate. Nevertheless the same shell has a point with first and second coordinates both equal to 1.

This applies to an adaptive choice of up to any fixed number of moves from a fixed finite menu. Include every possible product, the identity, and any signed permutations among the products. No intermediate integrality assumption is needed for the obstruction.

**Proof.** Include the identity in the finite list. For an odd integer \(r\ge7\), consider

\[
 X(r)=(1,r,(r^2-5)/4,2r^3),\qquad Y(r)=(1,1,(r^2+3)/4,2r^3).
\]

Both points are integral and primitive. The last two expressions with denominator four differ by two, and the difference of their squares is \(r^2-1\). The first three coordinates are odd and the last is 2 modulo 4, so their common squared norm is 7 modulo 8. Thus \(Y(r)\) is admissible.

Write each row evaluation on \(X(r)\) as \(P(r)/D\), using a common positive integer denominator and integer polynomials. The polynomials \(1,r,(r^2-5)/4,2r^3\) have distinct degrees, so a row evaluation is constant only for a multiple of the first coordinate row. At most one row of an orthogonal matrix can have this property.

Choose a prime \(q>5\) coprime to \(D\), and put \(r=q5^k\). If a nonconstant \(P\) satisfies \(P(0)=0\), then \(q\mid P(r)\). Whenever the evaluation is integral, it is either zero or has a prime factor outside \(\{2,3,5\}\).

For the remaining nonconstant polynomials choose \(k_0\) larger than all \(v_5(P(0))\) and large enough that every \(P(q5^{k_0})\) is nonzero. Choose \(K\ge1\) strictly larger than all 2- and 3-adic valuations of these nonzero values. Choose \(L\ge1\) with \(5^L\equiv1\pmod{2^K3^K}\). Along \(k=k_0+Lt\) the 2- and 3-adic valuations of each \(P(r)\) are consequently fixed. Its 5-adic valuation equals \(v_5(P(0))\), by choice of \(k_0\). If \(P(r)/D\) were a nonzero 5-smooth integer, then

\[
 |P(r)|\le D\,2^{v_2(P(r))}3^{v_3(P(r))}5^{v_5(P(r))}.
\]

The right-hand side is constant, while each nonconstant polynomial on this sequence grows in absolute value. Thus all sufficiently large \(t\) exclude 5-smooth integral outputs from every nonconstant row simultaneously. When the collection of remaining polynomials is empty one may take \(K=L=1\) and omit this step. The source has coordinates \(1\) and \(q5^k\), giving exactly one unwanted prime factor in the second slot. Inclusion of the identity shows that no initial pair has score zero. The norms grow strictly for large \(t\). ∎

### Exact example and independent enumeration

Set \(r=257\). All rational orthogonal matrices whose common denominator is at most 30 fail on \(X=(1,257,16511,33949186)\), whereas \(Y=(1,1,16513,33949186)\) represents the same integer \(1152547502741767\). Any row of such a matrix has a reduced representation \((a,b,c,e)/d\) with \(1\le d\le30\) and \(a^2+b^2+c^2+e^2=d^2\). The script `verify.py` enumerates every such row twice, using two-square pairings and an independent three-coordinate search with integer square roots. It also checks the row counts against Jacobi’s four-square identity. Among 57,160 primitive rows, two are the constant axis rows. Of the other rows 2,116 have integral output, none zero, and none 5-smooth. This enumeration even includes unit rows that might not extend to a rational orthogonal matrix of the specified height.

A larger denominator can succeed on this example. Acting on coordinates two and three, the rational reflection with block

\[
 \frac{1}{16385}\begin{pmatrix}-16383&256\\256&16383\end{pmatrix}
\]

maps \(X\) to \(Y\). `python3 verify.py` checks this identity using rational arithmetic.

### Relation to the previous checkpoint

W25’s `formal/Hadamard-descent.md` tests doubling and division by four. Its `obstruction/EXCEPTIONAL_ORBITS.md` rules out finite menus of norm similarities of scale \(1/4\) for descent from individual all-odd witnesses, using stabilized valuations. Its `obstruction/ADAPTIVE_ROTATION_TESTS.md` exhibits isolated examples for specified quaternion labels in a fixed shell. The present argument uses the explicit same-shell pair \(X(r),Y(r)\) to obtain infinitely many exactly-one-unwanted-factor inputs against arbitrary bounded menus of norm-preserving rational moves. A method that chooses unbounded denominators or constructs a different initial point is compatible with this result. The universal representation conjecture remains open.

The companion `rotation-height.md` strengthens bounded-menu failure to a power lower bound on the denominator of any successful rational rotation.
