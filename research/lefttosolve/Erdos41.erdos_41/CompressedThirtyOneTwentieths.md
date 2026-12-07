# A 31/20 cubic-price obstruction below rank \(2^{384018}\)

For every injective ordinary \(B_3\) row indexed by the one-based ranks through \(2^{384018}\), at least one rank satisfies \(20a_i>31i^3\). The same bound on the ratio of endpoints gives violations on all integer dilations of the compressed shell used below. The proof is finite and uses the original shared-site budget.

Use \(A=D=2^{28}\), \(B=A-1\), \(r=B/A\), \(J=16000A\), \(M=20A\), and the first thirteen integrated terms \(I_{12}\) in *FiniteEllipticCubicPrice.md*. Write \(\alpha=r^2\) and \(\Theta=\alpha(I_{12}-2^{-39})/(1-\alpha)\). Every physical offset shift \(s_d\) is at most \(s_0=A/16\). In fact \(t=12s_0=3A/4\), and the constant, linear and quadratic terms in \((1+1/(A-1))^t\) already sum to at least two: \(t/(A-1)\ge3/4\) and \(2t(t-1)\ge(A-1)^2\).

Instead of replacing every \(J-d-s_d\) by its minimum at the final offset, sum the lost first moment. Since \(K(t)\le 7t/6\) and every offset multiplicity is at most two,
\[
\sum_{d=0}^{M}m_d(d+s_d)K(\alpha^d)
\le \frac73\left(\frac{s_0}{1-\alpha}+\frac{\alpha}{(1-\alpha)^2}\right)=:T.
\]
Consequently replace the squared offset-signal lower bound by
\[
Z_0^2\ge2(D-1)^2r^{12}\big[J(2\Theta-1)-T\big]^2.
\]
The bracket is positive. Substituting into the old normalized denominator gives a rational lower bound greater than 1.550003958502.

## Rounding the absolute rank endpoints

Let \(K_j=A^{4(J-j)}B^{4j}\), \(T_j=K_j^3\), \(H=T_J\), \(N=K_0\), and let \(R=K_0/K_J=(A/B)^{4J}\). Take \(L=2^{288010}\), \(U=\lfloor K_J/L\rfloor\), \(\rho=2^{30}\), \(\delta=1/\rho\). Retain the original weights and accepted physical bins. Replace each \(K_j\) by \(k_j=\lfloor K_j/U\rfloor\), \(T_j\) by \(t_j=\lfloor T_j/U^3\rfloor\), and \(H\) by \(H'=t_J\).

The ratio satisfies \(R<2^{96002}\). Indeed \((1+1/(A-1))^{A-1}<e<11/4<2^{3/2}\); the exponential bound follows directly from its factorial series. Here \(4J/(A-1)<64001\). Thus \(L>R^3\). Also \(K_J\ge2L\), so \(K_J/(2L)\le U\le K_J/L\).

Every physical bin selected before rounding remains admissible because the floor of a sum dominates the sum of the floors. The new rank bounds satisfy \(k_j^3\le t_j\). An interval difference changes by less than one after flooring both scaled endpoints. The smallest original rank width is
\((A^4-B^4)B^{4(J-1)}\ge K_J/A\), since \(A^4-B^4\ge B^3\). Hence the minimum is at least \(\rho U\). The smallest physical width is similarly at least \(K_J^3/A\ge\rho U^3\), and \(H\ge\rho U^3\). Thus rescaled rank and physical widths are within the multiplicative factors \(1\pm\delta\) of their original values. This includes the terminal test cell of width \(2H'\).

Let \(S,Q,C,M_0\) denote respectively the old signal lower bound, weighted site charge mass, test norm and maximum site charge. The compressed signal \(S'\) can use the same set of labels, so \(U^2 S'\ge(1-\delta)^2S\). The charge and test norm satisfy \(U Q'\le(1+\delta)Q\), \(U^3 C'\le(1+\delta)C\). Also \((1-\delta)H\le U^3H'\le H\) and \(U k_0\le N\). After multiplying the squared signal and the two costs by \(U^{10}\), the signal retains at least the fraction \((1-\delta)^6\), the primitive cost grows by at most \((1+\delta)^2\), and the shared cost by at most \((1+\delta)U\).

The extra \(U\) in the shared cost is absorbed in exactly the same 16-term of the old *normalized* denominator. In *GeometricSeparation.sufficient*, before the terminal upper bound, the shared/primitive common-monomial ratio without the factor 16 is \(A^4 A^{12J}/B^{16J}\). Here
\[
U\,A^{12J}/B^{16J}\le (B^{4J}/L)\,A^{12J}/B^{16J}=R^3/L\le1 .
\]
Thus the compressed comparison remains valid if the old normalized ratio (using the 16-term) is multiplied by \((1-\delta)^6/(1+\delta)^2\). Its exact lower bound exceeds 1.550003946954. This strictly exceeds \(31/20\).

Apply the grid at rank dilation 20 and physical dilation \(31\cdot20^2\). Its largest rank is at most \(20k_0\le40LR<2^{384018}\). Thus every injective \(B_3\) row through the displayed integer horizon incurs a \(31/20\) violation. The numerical comparison is the separate pure rational scalar in *RmsCompressedHorizonScalar.lean*. This derivation does not assume a cubic cap outside the finite prefix.
