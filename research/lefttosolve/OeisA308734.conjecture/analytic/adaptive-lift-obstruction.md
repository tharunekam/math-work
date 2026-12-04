# An obstruction to lifting the free binary norm

Write a Sun representation as \(n=F+s\), where \(F=x^2+y^2\) and \(s=U^2+V^2\), \(U=2^a3^b\), \(V=2^c5^d\). The following concerns candidate inductions that send a representation of \(n\) to one of \(Qn+r\).

**Proposition.** For all integers \(Q\ge1\) and \(r\ne0\), there are infinitely many represented inputs \(n\) for which no choice of input and output representations has \(F_{\mathrm{out}}=QF_{\mathrm{in}}\). The new exponents and the input representation may depend arbitrarily on \(n\).

If \(2Q\) is a nonsquare, take \(t=2\). Its sole smooth offset is 2. Otherwise \(Q=2h^2\) for an integer \(h\), and we take \(t=14\). The first restricted square up to 14 is in \(\{1,4,9\}\), the second in \(\{1,4\}\). The possible offsets are \(2,5,8,10,13\). The remainders 12 and 6 are absent from the sums of two squares, while 9, 4 and 1 are available. Consequently the offsets in representations of 14 are exactly 5, 10 and 13. In both choices of seed, \(Qs\) is nonsquare for every offset in a seed representation.

Take \(n_j=4^jt\). Every representation of \(n_j\) arises by multiplying all roots of a representation of \(t\) by \(2^j\). Indeed a sum of four squares divisible by 8 has all four roots even. Modulo 4 the number of odd roots must be 0 or 4, and four odd squares have sum 4 modulo 8. Divide by four and iterate, observing that both restricted roots retain their required shape after division by two. Thus every input smooth offset is \(4^js\) for one of the seed offsets above.

An output with \(F_{\rm out}=QF_{\rm in}\) would force

\[
U'^2+V'^2-Qs4^j=r.
\]

Fix \(s\) and use the multiplicative group of triples whose coordinates are positive rational \(S\)-units for \(S=\{2,3,5\}\). The triple \((U'^2,V'^2,4^j)\) is in this finite-rank group. The displayed equation, divided by \(r\), has coefficients \(1/r,1/r,-Qs/r\). Each singleton summand is nonzero. A pair of the first two summands cannot vanish, and either remaining cancellation would make \(Qs4^j\) a square, contradicting the seed choice. The nondegenerate unit-equation theorem therefore gives only finitely many such triples. The third coordinate recovers \(j\). Taking the union over the finitely many seed offsets completes the proof. [Evertse, Schlickewei and Schmidt, Annals of Mathematics 155 (2002), Theorem 1.1](https://arxiv.org/abs/math/0409604)

This eliminates a uniform affine digit induction that multiplies the old free Gaussian norm by \(Q\). It allows arbitrary searches for new smooth exponents, arbitrary orientations of the free pair and selection of any old representation. A procedure that changes the free norm according to the individual coordinates, or is tailored to restricted input congruences excluding the displayed families, lies outside the proposition. The full four-square assertion remains open.
