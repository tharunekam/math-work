# Generic sections and a specialized auxiliary-point check

Let \(a^3=16889935468\), \(K=\mathbf Q(a)\), and \(h=57,868\). Set \(t=a/h\). The marked auxiliary model, in normalized coordinates, is
\[
 (t-1)w^2=t u^3-1,\qquad Q=(1,1).
\]
The generic calculation below determines the whole group over a function field that retains the square identity present in each specialization. The specialized computation tests nonrational coordinates in the two actual cubic fields with their indicated \(t\). Neither result proves a rank upper bound for the two specialized curves.

## A generic restriction that uses the square relation

For independent \(t\), take \(A/\mathbf Q(t)\) with short equation \(Y^2=X^3+B(t)\), where
\[
 B=-t^2(t-1)^3,\qquad X=t(t-1)u,\quad Y=t(t-1)^2w .
\]
The sextic cover \(s^6=B\), which trivializes this \(j=0\) twist, is an elliptic curve. Indeed
\[
 U=t(t-1)/s^2,\qquad V=t(t-1)^2/s^3,\qquad
 U^3=-t,\quad V^2=1-t,\quad UV=-s.
\]
Thus its smooth projective model is \(E_0:V^2=U^3+1\). The marked section is the identity morphism from this curve to \(E_0\). Over algebraically closed constants, sections correspond to morphisms commuting with the deck action and the matching order-six automorphism of \(E_0\). Any morphism of elliptic curves is the sum of a group homomorphism and a translation. The translation must be fixed by the primitive sixth-root automorphism; the difference of 1 and that root is a unit in the Eisenstein integers, so the translation is zero. The endomorphism ring is the commutative ring \(\mathbf Z[\zeta_3]\). Over the rational constants its conjugation-invariant part is \(\mathbf Z\). Therefore \(A(\mathbf Q(t))=\mathbf ZQ\).

Both specializations satisfy \(j^2=(t^3-1)/3\) with rational \(j\): the positive values are \(29815/171\) and \(2497/868\), respectively. Even after imposing this identity generically, one has
\[
 A\bigl(\mathbf Q(t,j)\bigr)=\mathbf ZQ.
\]
To see this, twist \(B\) by \(((t^3-1)/3)^3\) and remove the sixth-power factor \(((t-1)/3)^6\). The new short coefficient is
\[
 B'=-27t^2(t^2+t+1)^3 .
\]
Its sextic trivializing cover has the genus-two model
\[
 C:\ y^2=-3(x^6+x^3+1),\qquad t=x^3,\quad s=xy.
\]
These formulas give \(s^6=B'\); conversely \(x=-3t(t^2+t+1)/s^2\). The deck action on the trivialized constant elliptic curve has full order six (the zero multiplicities 2 and 3 in \(B'\) already force this).

There are two degree-two elliptic quotients of \(C\). With \(b=x+1/x\) and \(d_\pm=y(x\pm1)/x^2\), they have equations
\[
 d_\pm^2=-3(b\pm2)(b^3-3b+1).
\]
Each has a rational point at the zero of its linear factor. The two deck involutions \(x\mapsto1/x,\ y\mapsto\pm y/x^3\) differ by the hyperelliptic involution. The pulled-back differentials consequently lie in opposite eigenspaces. They span the two-dimensional differential space on \(C\), proving that its Jacobian is isogenous to the product of the two elliptic quotients in characteristic zero.

Both quartics have good reduction at 5 (the cubic factor has discriminant 81 and its values at \(2,-2\) are \(3,-1\)). Their point counts over \(\mathbf F_5\) are 3 and 9, so both reductions are ordinary. The constant curve \(E_0\) has 6 points, hence is supersingular at 5. Elliptic curves isogenous over the algebraic closure have isogenous geometric good reductions, so neither quotient is geometrically isogenous to \(E_0\). Thus \(\operatorname{Hom}(\operatorname{Jac}C,E_0)=0\). Every map from \(C\) to \(E_0\) is constant, and equivariance for the primitive order-six action forces this constant to be the origin. The quadratic twist by \((t^3-1)/3\) therefore has trivial group over \(\mathbf Q(t)\). If \(S\) is a point over \(\mathbf Q(t,j)\), then \(S-\sigma S\) is anti-invariant for the quadratic involution and corresponds to a point on this twist. Therefore \(S=\sigma S\), proving the displayed exact generic group, including divisibility.

## A specialized search over the cubic field

For each \(h\) use the following eight nonrational elements \(s\) of \(K\):
\[
 t,\quad t^2,\quad t/j,\quad t^2/j,\quad (t-1)/j,\quad
 (t^2+t+1)/j,\quad a,\quad a/2566 .
\]
The last denominator balances the magnitude of the real root. Search for normalized \(u\) in the two sets
\[
 (A+Bs)/(C+Ds),\qquad (A+Bs+Cs^2)/D,
\]
with all four integer coefficients of absolute value at most 22 and common gcd 1. Fix the sign by \(D>0\), allowing \(D=0,C>0\) in the first set. For a linear fraction require \(AD-BC\ne0\), and for a quadratic numerator require \((B,C)\ne(0,0)\). Thus the search specifically tests nonrational \(u\)'s. These are finite sets of presentations and may overlap for different \(s\).

For \(u=f/g\) and a degree-one residue map at a prime of good denominators, a necessary square condition is that \((t-1)g(tf^3-g^3)\) be a square in the residue field; it equals \(((t-1)g^2w)^2\). Zero denominators and zero squares are conservatively retained. For finite nonzero \(g\) the program uses the equivalent square test on \((t-1)(tu^3-1)\). Every discarded presentation thus fails at a specified residue embedding. These are square tests on actual cubic-field points; no restriction to a subgroup of rational elliptic points is used.

For every \(s\) on each curve the totals are 1874480 fractional and 1843800 quadratic presentations. In all 59492480 presentations there was one survivor on each curve,
\[
 u=\frac{t+8}{4(t-1)}=\frac{X(2Q)}{X(Q)}.
\]
The equality follows from the short Weierstrass doubling formula. Its normalized second coordinate is \((t^2-20t-8)/(8(t-1)^2)\) up to sign. These two controls are already in the marked cyclic groups. No independent point lies in the stated sets.

## Rank calculations applicable to the two specializations

Denis Simon's number-field two-descent applies because these curves have no rational two-torsion. For the actual \(K\)-models, its cubic algebra of nonzero two-torsion coordinates is the pure field of degree nine described in the [model packet](../elliptic-six-models/README.md). Three-isogeny descent over number fields provides an alternative in two degree-six mirror algebras. The quadratic-extension rank average does not specialize to an upper bound for either \(h\). A rank-one certificate would require individual Selmer dimensions or equivalent global information. [Simon, Computing the Rank of Elliptic Curves over Number Fields](https://doi.org/10.1112/S1461157000000668); [Bhargava, Klagsbrun, Lemke Oliver and Shnidman, Three-isogeny Selmer groups and ranks of abelian varieties in quadratic twist families over a number field](https://arxiv.org/abs/1709.09790).

The arithmetic replay uses Node.js:

~~~sh
node search.cjs > replay.json
cmp result.json replay.json
~~~
