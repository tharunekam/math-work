# The full generic Mordell–Weil groups for odd resonant heights through 31

For every odd integer \(3\le h\le31\), the resonant curve of ResonantSquareHeight.md over \(K=\mathbb Q(T)\) satisfies
\[
 E_h(K)=\mathbb Z P_0\oplus\mathbb Z P_H\oplus\mathbb Z L\oplus E_h[2],
 \qquad E_h[2]\simeq(\mathbb Z/2)^2.
\]
Here \(H=h^2\), \(P_0=(0,1)\), \(P_H\) is its signed fixed-height section, and \(2L=U+P_0=V-P_0\) for the adjacent Pell sections \(U,V\). ResonantH3MordellWeil.md establishes the first height. The attached verifier and receipt treat the other fourteen.

Consequently the only abscissas in \(\mathbb Q[T]\) for these curves are \(0,H,x(V),x(R),x(U)\), with the regular section \(R=T_C-P_0\). The saturated marked span in ResonantLaurentReflection.md and its small-height predecessors is now the full function-field group. A rational function assuming integral values at infinitely many positive integer parameters is polynomial: its polynomial part has bounded denominator on integers and the proper remainder tends to zero. This also rules out an additional rational section giving integral marks on infinitely many such parameters. An individual specialized fiber can have higher rank.

## Exact two-descent

Set \(B=(H-1)/2,\ s=BT,\ g=h(H-1)\). The coefficients are \(A=(s^2-B^2)/(HB^2)\), \(E=(s^2-(B+1)^2)/H^2\), and \(C\) comes from the signed Pell recurrence in ResonantSquareHeight.md. Specifically let \(a=gA,b=gE,N=1+2HE\), start at \(u_0=0,u_{-1}=a+b-2N\), and take consecutive negative indices by \(u_{j-1}=(4N^2-2)u_j-u_{j+1}+2(a+b)\). With \(j=-(h+1)/2\), put \(u=u_j,v=u_{j+1},2Nw=u+v-a-b\). Then \(gC=u+v+2w\), and the normalized adjacent abscissas are \(gu,gv\).

Choose a positive common denominator \(d\) of \(A,E,C\), and set \(A'=dA,E'=dE,C'=dC\). The scaled monic model \(X=d^2AECx\) has roots \(r_1=-A'E',r_2=-A'C',r_3=-E'C'\). The squareclasses \(d_i=X-r_i\) have square product and Kummer kernel \(2E(K)\); at a root replace its zero coordinate by the product of the two nonzero differences, and use trivial squareclasses at infinity.

Each irreducible horizontal collision factor \(f\) contributes one bit \(b_f\), the common parity of the two colliding coordinates. At a good place an integral \(X\) can meet at most one root, where its order is even by the product condition, and a pole has even order. At a collision the noncolliding coordinate also has even order. The constants in \(d_1,d_2\) use only sign and primes dividing the contents of the three integral root differences, by the same good-place argument for the vertical Gauss valuations. The constant in \(d_3\) is their product. Each Kummer mask first lists the horizontal bits, then the signed prime bits of \(d_1,d_2\). The receipt gives each precise order.

The good model at infinity after \(X\mapsto X/s^{2h+2}\) gives two degree-parity rows. For a finite collision of roots \(i,k\) modulo \(f\) with remaining index \(l\), the residual squareclass relation is
\[
 \overline{d_l}=(\overline{r_i-r_l})^{b_f}.
\]
At a simple collision approached by \(X\) the minimum of the contact orders equals one, hence both are odd and the third specializes to \(r_i-r_l\). Away from that root, the colliding coordinates have equal residual units after square normalization and force the third to be square. At each double collision \(A=0,C=E\) or \(E=0,C=A\), the right-hand base \(r_i-r_l\) is already square. This gives the same relation at all contacts, including poles and torsion points, as detailed for \(h=3\) in the preceding paper.

For a row \((p,t,j)\) the factor \(f_j\) has a simple root \(t\bmod p\), no other factor vanishes there, and the three root values have exactly the indicated collision. Its simple lift embeds the residue number field into \(\mathbb Q_p\), where Legendre symbols of the remaining units give the required binary equation. In each of the fourteen separate calculations the equations have binary rank exactly five below their column count. Therefore \(\dim E_h(K)/2E_h(K)\le5\). The curve is nonisotrivial (it has good and multiplicative fibers), so function-field Mordell–Weil and the four rational two-torsion points give free rank at most three.

The verifier factors every collision polynomial over the rationals. For a primitive polynomial \(f\) with leading coefficient \(c>0\), it factors \(f/c\) over the indicated good finite field by distinct-degree and equal-degree factorization. Each nontrivial partition of those factors is checked, up to exchange of the two parts. For a current monic lift \(cGH\equiv f\bmod M\), corrections solve \(H\Delta G+G\Delta H=(f-cGH)/(Mc)\bmod p\) by polynomial Euclidean inversion. If a rational primitive factor with leading coefficient \(a\mid c\) existed, its multiple by \(c/a\) would be the uniquely centered lift of \(cG\) when \(M>2c\,2^{\deg f}\|f\|_1\). This coefficient bound follows from the coefficient bound in terms of Mahler measure and \(M(f)\le\|f\|_1\). Taking primitive parts, testing integer division and recursively exhausting all partitions proves that every recorded factor is irreducible. The factors reconstruct each of the three differences with its multiplicity. They are distinct modulo associates.

## Index and torsion

For each height there are exactly four \(I_4\) and \(6h-2\) fibers of type \(I_2\). The model at infinity is good, so \(\chi=h+1\). The elliptic-surface height pairing has denominator dividing four, including mixed pairings of arbitrary rational sections. At a simple nodal fiber the correction is \(1/2\); at a double collision it is \(3/4\) at first-order contact with one of the two roots and \(1\) at contact of order at least two with both. These are the component calculations of ResonantH3MordellWeil.md. The verifier obtains every contact directly by polynomial divisibility, tests the intersection with the zero section in the good infinity model, and applies the height formula. For \(P_0,P_H,V,U\) the four self-heights are \(h-1,h+1/2,3h-3,3h+1\), respectively. [Schütt and Shioda, *Elliptic surfaces*, §11.8 and Table 4](https://arxiv.org/pdf/0907.0298#page=51)

From the adjacent section relations one obtains \(\langle U,P_0\rangle=-h\). Reflection \(T\mapsto-T\) fixes \(U,P_0\) and negates \(P_H\), so both pairings with \(P_H\) vanish. Since \(2L=U+P_0\),
\[
 4\operatorname{Gram}(P_0,P_H,L)=
 \begin{pmatrix}4h-4&0&-2\\0&4h+2&0\\-2&0&2h\end{pmatrix}.
\]
This matrix is positive definite. The sections are independent, and their index squared in the full free group divides \((4h+2)(8h(h-1)-4)\).

For each possible index prime \(\ell\) specialize to \(T=1+2H\). At the listed good primes the program enumerates every point and every \(\ell\)-multiple of the finite group. It uses the signed rational half in ResonantMarkedGroup.md and verifies its double at each prime. At two, all 31 nonzero words in the three generators and two torsion generators are tested; at odd \(\ell\) only the three free coefficients are needed, since the two-torsion is already \(\ell\)-divisible. Every nonzero word fails at some good prime. The receipt gives every eliminated word, with coefficients encoded as digits from lowest to highest in generator order. Separate good reductions have point-count gcd four and each residue characteristic is excluded at another good prime. Prime-to-residue-characteristic torsion injectivity thus gives exactly the four rational two-torsion points and legitimizes the odd-prime test. These calculations remove every possible index.

The script verify-resonant-generic-groups.cjs takes no input. Its standard output is resonant-generic-groups.json. W122 supplied the fixed, regular and adjacent Pell construction and independently reviewed the local Kummer and height arguments in the first height. W100 derived the resonant family, the group identities and rational half, the complete generic two-descent and these lattice and saturation certificates. The all-odd marked-span result applies beyond the finite range of the present complete-group theorem.
