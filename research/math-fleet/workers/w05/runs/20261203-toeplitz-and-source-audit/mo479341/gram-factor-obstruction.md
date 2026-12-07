# A definite Schur Gram pencil with a mixed irreducible factor

This example tests an inference for Stanley’s refined meander determinant. It has homogeneous entries, a positive scalar coefficient on the highest power sum, positive semidefinite Schur coefficient matrices, and the predicted two-letter divisibility for each factor. One of its two irreducible factors has mixed Schur coefficients. The example comes from a constant orthogonal compression of the symmetric-group character kernel. Its basis vectors are linear combinations of permutations. Realizing the full noncrossing matching basis introduces an additional condition.

## The pencil

Work over the rational symmetric-function ring, with power sums \(p_i\) of degree \(i\). Write
\[
 a=s_{(3,1,1)},\qquad b=s_{(2,2,1)},\qquad
 h=s_{(9,1)}+2s_{(8,1,1)},\qquad \nu=(4,4,2),\qquad
 t=(a+b)^2+h-s_\nu .
\]
Define the real symmetric two-by-two matrix of degree ten by
\[
 M=tI+\begin{pmatrix}a^2-b^2&2ab\\2ab&b^2-a^2\end{pmatrix}.
\]
Its determinant is \(q_-q_+\), where \(q_\pm=t\pm(a^2+b^2)\), by the identity \((a^2-b^2)^2+4a^2b^2=(a^2+b^2)^2\).

Products of degree-five symmetric functions contain no \(p_{10}\). The coefficient of \(p_{10}\) in \(s_\lambda\) is the value of the irreducible character at a ten-cycle divided by ten. It is zero unless the shape is a hook, in which case the character is the sign determined by the hook height. Thus \([p_{10}]h=(-1+2)/10=1/10\) and \([p_{10}]s_\nu=0\). In particular, \(10M\) is monic in \(p_{10}\). Both \(q_\pm\) are irreducible over the rational power-sum ring, since each is a polynomial of degree one in \(p_{10}\) with a nonzero rational leading coefficient. They differ by the nonzero \(2(a^2+b^2)\).

## Signs

For a partition \(\lambda\) let \(A,B,C\) be the respective coefficients of \(s_\lambda\) in \(a^2,b^2,ab\). All three are nonnegative by the Littlewood–Richardson rule. On three letters one has \(a=(xyz)s_{(2)}\) and \(b=(xyz)s_{(1,1)}\). Multiplication by \((xyz)^2\) shifts each of three parts up by two. The Pieri products before that shift are
\[
 s_2^2=s_4+s_{31}+s_{22},\quad
 s_{11}^2=s_{22}+s_{211}+s_{1111},\quad
 s_2s_{11}=s_{31}+s_{211},
\]
where the four-row term vanishes on three letters. The coefficients of length-at-most-three shapes are unchanged by this specialization. At \(\lambda=\nu\) the triple is therefore \((1,1,0)\). Here \([s_\nu]M=I\). Every other coefficient matrix is
\[
 (A+B+2C+[s_\lambda]h)I+
 \begin{pmatrix}A-B&2C\\2C&B-A\end{pmatrix}.
\]
Its smaller eigenvalue is nonnegative because
\(\sqrt{(A-B)^2+4C^2}\le |A-B|+2C\le A+B+2C\).
The coefficient at \((9,1)\) equals \(I\), since \(a,b\) vanish on two letters. In particular \(M(1,0,\ldots,0)\) is positive definite, using \(s_\lambda(1,0,\ldots,0)=f^\lambda/10!>0\) in power-sum coordinates.

The factor \(q_-\) satisfies
\[
 q_-=2ab+h-s_{(4,4,2)}.
\]
Its coefficients at \((4,4,2)\) and \((9,1)\) are respectively \(-1\) and \(1\). Neither overall sign is Schur-positive. Both factors specialize on two letters to
\[
 q_\pm[x+y]=s_{(9,1)}(x,y)
 =xy\,\Phi_3(x,y)\Phi_9(x,y).
\]
The full order-ten noncrossing determinant has \(s_{(9,1)}(x,y)^{81}\) as a factor up to scalar, by the [two-letter formula](all-n-constraints.md) and \(f^{(9,1)}=9\). Thus even their product meets the two-letter divisibility requirement for a divisor of that full determinant.

## Constant subspaces

The same three-letter Pieri computation gives \((A,B,C)=(1,0,0)\) at \((6,2,2)\) and \((1,0,1)\) at \((5,3,2)\). Neither shape occurs in \(h\). The two coefficient matrices there are respectively
\[
 \begin{pmatrix}2&0\\0&0\end{pmatrix},\qquad
 \begin{pmatrix}4&2\\2&2\end{pmatrix}.
\]
They have no common invariant line, over either the reals or the complexes. Schur functions of a given degree form a basis, so constant simultaneous block diagonalization of \(M\) would simultaneously reduce these coefficient matrices. Even constant real congruence into two scalar blocks is impossible. Such a congruence would also send the scalar \(p_{10}\) coefficient to a diagonal matrix, making its two columns orthogonal. Normalizing those columns would give an orthogonal block diagonalization.

There is a direct relationship to the actual character Gram construction. Index the full \(S_{10}\) kernel \(H_{\sigma,\tau}=p_{\operatorname{type}(\sigma^{-1}\tau)}\) by every permutation. By character orthogonality the group Fourier transform sends \(H\) to block scalars \((10!/f^\lambda)s_\lambda I_{(f^\lambda)^2}\). Let \(K_\lambda=[s_\lambda]M\). Its rank is at most \((f^\lambda)^2\). Indeed the trivial and sign coefficient matrices vanish since their shapes cannot contain either \((3,1,1)\) or \((2,2,1)\) and do not occur in \(h\). Every other \(S_{10}\) irreducible has dimension at least two.

Choose a rectangular \(B_\lambda\) with \((f^\lambda)^2\) rows such that \(K_\lambda=(10!/f^\lambda)B_\lambda^*B_\lambda\), and stack these matrices into \(B\). In Fourier coordinates \(M=B^*HB\). Also \(B^*B=M(1,0,\ldots,0)>0\), since that specialization of \(H\) is the identity. Replacing \(B\) by \(B(B^*B)^{-1/2}\) gives an actual isometry and only changes the determinant of the compressed pencil by a positive rational scalar \(1/\det(B^*B)\). All irreducible factors and their signs therefore persist. This compression does not arise here from selecting the full noncrossing coordinate basis.

## Any fixed number of letters

The obstruction to detecting the sign by specializing to a bounded number of letters persists in arbitrarily high degree. Fix \(k\ge2\), set \(r=k+1\) and \(n=2r+4\), and write \(1^m,2^m\) for repeated parts. Set
\[
 a=s_{(3,1^{r-1})},\qquad b=s_{(2,2,1^{r-2})},\qquad
 \nu=(4,4,2^{r-2}).
\]
On \(r\) letters \(a,b\) equal the determinant times \(s_2,s_{11}\), respectively. Take the smallest even integer \(j\ge k\) and set \(h=s_{(n-1,1)}+2s_{(n-j,1^j)}\). The two hooks have respective heights one and even \(j\), giving \([p_n]h=1/n\). The calculations above carry over, with the Pieri comparisons shifted by a rectangular \(2^r\). In at most \(k\) letters the two factors both restrict to \(s_{(n-1,1)}\), which is Schur-positive. The coefficient at \(\nu\) in \(q_-\) is still \(-1\). For \(k>2\), this proves the assertion about the specialized Schur signs. The exact full-meander specialization used above is known on two letters.

These examples leave the original full-basis conjecture open. A proof would need a property capable of distinguishing the specified noncrossing basis from the compressions above.

## Further tests from the actual meander matrix

The order-ten example also fails a classical specialization test. In the specialization \(p_i=-2\) for every \(i\), the duality identity is
\[
 s_\lambda[-1-1]=(-1)^{|\lambda|}s_{\lambda'}[1+1].
\]
Each shape in \(h\), the shape of \(a\), and \(\nu\) have more than two columns. Thus \(q_-(-2,\ldots,-2)=0\). The classical determinant \(D_{10}(-2)\) is nonzero, since \(U_i(-2)=(-1)^i(i+1)\) in the [classical product](all-n-constraints.md). Consequently even the individual factor's specialization fails to divide that product. The constructed pencil also imposes no full noncrossing coordinate basis or dihedral multiplicities.

In fact the full matrix imposes a dual set of restrictions. Write \(\omega(p_i)=(-1)^{i-1}p_i\), so \(\omega s_\lambda=s_{\lambda'}\). A permutation \(\pi\) has sign \(\prod_{c\text{ cycle of }\pi}(-1)^{|c|-1}\). Therefore \(\omega H_n=JH_nJ\), where \(J_{uu}=\operatorname{sign}(\sigma_u)\), and \(\omega F_n=F_n\). Every irreducible factor is carried to an irreducible factor with the same multiplicity. Both \(g[x+y]\) and \((\omega g)[x+y]\) must be nonzero and obey the two-letter cyclotomic divisibility constraints. Equivalently this tests both the two-row and two-column Schur coefficients. The displayed \(q_-\) has \((\omega q_-)[x+y]=0\).

Finally, if \(g\mid F_n\) and \(d=\deg_{p_n}g\), the [weighted-degree result](all-n-constraints.md) gives degree \(nd\) and nonzero coefficient of \(p_n^d\). Every weight-\(nd\) monomial in \(p_1,\ldots,p_n\) contains at least \(d\) power sums, with equality only for \(p_n^d\). On setting all \(p_i=z\), this proves \(\operatorname{ord}_{z=0}g(z,\ldots,z)=d\). The nonzero pure \(p_1^{nd}\) coefficient gives degree precisely \(nd\) after that specialization. Every root of the resulting polynomial is a root of some \(U_i(z)\), \(1\le i\le n\), and hence real and strictly between \(-2\) and \(2\). These conditions follow because its complementary factor specializes to a nonzero polynomial and their product is \(D_n(z)\).

After normalization by the coefficient of \(p_1^{nd}\), scalar associates coincide. If \(n\) is even and \(d\) is odd, \(\omega\) changes the sign of the nonzero \(p_n^d\) coefficient and preserves the \(p_1^{nd}\) coefficient. Thus every such irreducible factor is paired with a *distinct* conjugate factor of the same multiplicity. Their ordinary one-parameter specializations reflect the root set through zero, since homogeneity gives \((\omega g)(z,\ldots,z)=(-1)^{nd}g(-z,\ldots,-z)\).
