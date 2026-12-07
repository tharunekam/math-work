# The centered seven-term quotient has absolutely simple genus-six Jacobian in every case

For each of the 22 necessary ratios r=b/a arising at interval length seven, let C_r be the quotient of the smooth projective curve F(y)=rF(x) by (x,y)↦(−x,−y), where F(z)=z(z²−1)(z²−4)(z²−9). Its Jacobian is geometrically simple of dimension six. Consequently no C_r has a nonconstant map over any number field to a curve of genus one through five. This establishes that an elliptic or genus-two factor of this particular quotient cannot supply the logarithm bounds used at lengths five and six. It leaves possible maps out of the original degree-seven curve and higher coverings open.

## Curve and point counts

The original plane model has degree seven. In the affine chart its only possible singularities satisfy F′(x)=F′(y)=0 and F(y)=rF(x). Write H(t)=Res_z(F(z)−t,F′(z)). At all witness primes p, a,b,7 are invertible and gcd(H(t),H(rt))=1 modulo p, which proves absence of affine singularities. Each point at infinity has nonzero partial derivative of the highest form y⁷−r x⁷, so the reduction is smooth there too. This proves good reduction for the plane curve and the tame involution quotient at all displayed primes, and proves smoothness in characteristic zero. Its genus is 15. The involution has one finite fixed point (0,0) and all seven geometric points at infinity, giving genus six for the quotient by Riemann–Hurwitz. Over Q, the affine quotient is trigonal with variables t=y/x and w=x²:

    (t⁷−r)w³−14(t⁵−r)w²+49(t³−r)w−36(t−r)=0.

Fix a field with q=p^j elements, j=1,…,6. The rational fibers of the degree-two quotient contribute two in total when one counts preimages on the original curve and on its quadratic twist by the involution. At a branch point each contributes one. Thus twice the quotient count equals the sum of both plane counts. The affine equation for the twist is F_d(y)=rF_d(x), where

    F_d(x)=x(dx²−1)(dx²−4)(dx²−9).

Here d is a nonsquare for the twist, and d=1 for the untwisted curve. Indeed over the quadratic extension, scaling both affine coordinates by √d gives the original equation and conjugation acts by the involution. Both planes have as many points at infinity as there are seventh roots of r.

For each d count preimages of every finite field value of F_d. The number of pairs giving the equation is the dot product of the histogram with its multiplicative shift by r. count.cpp constructs the finite field as F_p[T]/f using each row of primitive.txt, and verifies that powers of T run exactly once through every nonzero element. A generator is a nonsquare. Polynomial evaluation then uses exact multiplicative exponents and subtraction of the constants 1,4,9 in the power basis. Every histogram bin is explicitly bounded by seven and every histogram has total q. Newton identities recover the first six coefficients of the degree-twelve Jacobian Frobenius polynomial from the six quotient counts. The reciprocal functional equation determines the remaining coefficients.

## Absolute simplicity

In each case at least one good p has irreducible Frobenius polynomial f_p of degree twelve in Q[X]. To rule out a splitting over an extension it suffices to check that none of its distinct roots has root-of-unity ratio to another. If such a ratio had order m, its Galois orbit would have at most 12·11=132 elements, hence φ(m)≤132. The elementary product for φ shows φ(m)²≥m/2: in the product φ(m)²/m each prime-power factor is at least one except possibly the single factor 1/2 from 2¹. It therefore suffices to consider m≤34,848. Let M be the least common multiple of all m in that interval with φ(m)≤132.

Work in A=Q[X]/(f_p). The packet certifies that 1,X^M,X^(2M),…,X^(11M) are linearly independent. It uses the determinant of their twelve coefficient vectors after reduction modulo the recorded auxiliary prime, with the computation taking place in F_ell[X]/(f_p). Every determinant in absolute.json is nonzero. Thus all twelve roots have distinct M-th powers. Since f_p is irreducible the Galois orbit of any root π remains of size twelve after raising to any positive power. Consequently the Frobenius characteristic polynomial is irreducible over Q after every finite field extension. A geometrically proper abelian subvariety over the algebraic closure of the residue field would descend to a finite extension, contradicting that irreducibility. Specialization of a proper abelian subvariety at good reduction after extending the field, or equivalently specialization of its rational projector, proves the same assertion in characteristic zero.

For a nonconstant morphism from C_r to a curve D the induced Jacobian map J(C_r)→J(D) is surjective, since pushforward after pullback is multiplication by the degree. The asserted nonexistence of intermediate-genus maps follows. In particular the geometric simplicity condition used in Gaudron-type arguments does hold on J(C_r) itself; effective rank, heights, and period data would still be needed there.

## Replay

Run python replay.py --gp /absolute/path/to/gp with PARI/GP 2.17.2, Python/SymPy, and a C++17 compiler. All coefficients and finite-field witnesses are in the source packet. The largest enumeration is over 17⁶ elements. The implementation uses approximately 220 MB working RAM. None of the counts is an integer-point height cutoff.
