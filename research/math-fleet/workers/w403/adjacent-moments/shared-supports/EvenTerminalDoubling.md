# Square-root separation in every degree

Let \(g=bk\) be the even terminal gap in the W403 comparison, with \(b>1\) dividing both \(g\) and the exponent \(J\) of the leading power of two. Write \(Q_{k,b}\) for the polynomial part at positive infinity of the monic Laurent expansion of \(\prod_{i=1}^{bk}(x+i)^{1/b}\). The local-prime argument already shows \(Q_{k,b}(p)\ne2^{J/b}\) at every integer \(p\) when \(k\) has an odd prime factor, and at odd \(k\) by its exact two-adic denominator. Here the remaining degrees are settled for **all even \(b\)**, including \(b=2\). [Odd-prime and odd-degree arguments](TerminalLocalPrimes.md)

**Theorem.** Suppose \(b\) is even and \(k=2^a\ge2\). At every integer \(p\),
\[
                         \nu_2(Q_{k,b}(p))=k-2 .
\]
Consequently the only integral power of two this value can equal is \(2^{k-2}\). This power cannot be the target power in the actual moment comparison. Indeed \(P/2<K=2^J\) with \(P=\prod_{i=1}^{g}(p+i)\) yields \(J/b>k\log_2(p+1)-1/b\ge k-1/b\). Since \(b\mid J\), the integer \(J/b\) is at least \(k\). Thus the rational comparison gap from \(2^{J/b}\) holds at every actual order \(p\ge1\). Thus the effective leading estimate \(2^R\le C_g p^{k-1}\) has an elementary computable comparison for every even \(b\), in every polynomial degree. For ordinary square roots this includes all even terminal gaps. The original equality of moments remains open in general. [Leading comparison](TerminalRootSeparation.md)

## A bound for negative Laurent coefficients

Write \(m=2^a\ge4\). Fix an integer shift \(s\), and put
\[
 F(X)=\prod_{i=1}^{bm}(X+s+i)^{1/b},\quad
 G(X)=\prod_{i=1}^m(X+s+i),\quad
 H(t)=\prod_{j=0}^{b-1}(1+jt)^{1/b}=\sum_{r\ge0}h_rt^r.
\]
Each formal root has monic or constant-one normalization. Grouping the factors gives
\[
              F(X)=G(X)\prod_{i=1}^m H\bigl(m/(X+s+i)\bigr).
\]
For every \(r\), \(\nu_2(h_r)\ge-r-\nu_2(r!)\). Indeed the coefficient of \(t^j\) in \(\log H\) has valuation at least \(-1-\nu_2(j)\): the power sum of a block of \(b\) integers is divisible by \(2^{\nu_2(b)-1}\). In the formal exponential a partition \(\sum jh_j'=r\) contributes denominator valuation at most \(\sum h'_j+\nu_2(\prod j^{h'_j}h'_j!)\le r+\nu_2(r!)\), using permutation cycle counts. [Power-sum lifting](TerminalLocalPrimes.md)

A term with total perturbation order \(n\ge1\) in the grouped expansion is a rational scalar times \(G(X)/\prod_{j=1}^n(X-y_j)\); the nodes \(y_j\) are integers and may repeat. The scalar has two-adic valuation at least \(an-n-\nu_2(n!)\), since the product of the factorials in the separate \(H\) factors divides \(n!\). In particular this is positive for \(a\ge2\). Division by a monic integer polynomial gives an integral polynomial quotient. It follows that the polynomial part of \(F\) has two-adically integral coefficients.

For each \(h\ge1\), the coefficient of \(X^{-h}\) in this rational function before the scalar multiplication is the order-\((n-1)\) divided difference of \(X^{h-1}G(X)\) at \(y_1,\ldots,y_n\). Indeed a divided difference is the coefficient of \(X^{-1}\) after division by the product of the \(X-y_j\); this identity holds for repeated nodes by polynomial continuation. Its valuation is at least
\[
                 B(m,n-1)=\sum_{d=1}^{a}
                      \max(\lfloor m/2^d\rfloor-(n-1),0).
\]
To see this, apply the divided-difference product rule to \(X^{h-1}\) and the successive linear factors of \(G\). An order above one on a linear factor vanishes. In a nonzero term, deleting \(j\le n-1\) differentiated linear factors leaves at most \(j+1\) consecutive runs of undifferentiated factors, each at an integer node, with lengths \(u_i\). A run of length \(u_i\) is divisible by \(u_i!\). Divided differences of \(X^{h-1}\) at integers are integers. Since \(m=j+\sum u_i\), for every \(d\) the inequality
\(j+\sum(u_i\bmod 2^d)\le(j+1)2^d-1\)
gives \(\sum\lfloor u_i/2^d\rfloor\ge\lfloor m/2^d\rfloor-j\). Summing the nonnegative lower bounds proves the claim.

Every negative coefficient of \(F\) consequently has valuation at least \(m-3\). Only finitely many perturbation orders contribute to any one coefficient. At \(a=2\) the scalar estimate alone gives \(2n-n-\nu_2(n!)\ge1=m-3\). For \(a\ge3\), adding the bounds gives
\[
 (m-1)+a+\sum_{j=0}^{a-1}\max(n-1-2^j,0)-n-\nu_2(n!).
\]
The terms after \(m-1\) sum to at least \(-2\). For \(1\le n\le5\) this follows by direct substitution at \(a=3\), which minimizes the expression. For \(n\ge6\), the first three terms of the sum of maxima contribute \(3n-10\), and \(\nu_2(n!)\le n-1\).

The \(X^{-1}\) coefficient vanishes exactly. In the centered coordinate \(Y=X+s+(bm+1)/2\), the product under the root is even. The Laurent powers in \(F\) are \(Y^{m-2j}\), and \(m\) is even. Translating back takes a polynomial to a polynomial and each \(Y^{-h}\), \(h\ge2\), to terms starting at \(X^{-h}\).

## Doubling the degree

Split the \(2bm\) shifted consecutive roots into even and odd ones. For suitable integer shifts \(u,v\) their monic roots are \(2^m F_u(X/2)\) and \(2^m F_v((X+1)/2)\), where \(F_s\) denotes the preceding degree-\(m\) Laurent series at shift \(s\). The polynomial parts of the two scaled series are two-adically integral. At \(X=0\) the even block has polynomial value \(2^m Q_{m,b}(u)\); the odd block has an odd polynomial value: the leading monic term gives one modulo two and all lower coefficients acquire a factor of two.

A Laurent term of degree \(-h\) in either block starts at \(h\ge2\) and gains a factor \(2^{m+h}\) on scaling. By the negative-coefficient bound, its scaled coefficients have valuation at least \(m+h+(m-3)\ge2m-1\). Translation by one preserves this bound. In the product of the two blocks, the constant coefficient therefore equals the product of their polynomial constant coefficients modulo \(2^{2m-1}\). If \(\nu_2(Q_{m,b}(u))=m-2\), that product has exact valuation \(2m-2\). This proves the induction step.

For \(k=2\) let \(z=2p+g+1\). The identity \(12Q_{2,b}(p)=3z^2-g^2+1\) gives valuation zero since \(g=2b\) is a multiple of four. For \(k=4\) the first two centered even coefficients give
\[
        720 Q_{4,b}(p)=
        45z^4-30(g^2-1)z^2+(g^2-1)(g^2+11).
\]
Now \(8\mid g\). Substituting \(z^2=1+8t\), the right side is \(64+64(t+t^2)\equiv64\pmod{128}\). As \(\nu_2(720)=4\), the required valuation is two. Doubling from \(m=4\) proves every larger power-of-two degree.

## Quartic degree for odd root orders

The degree-four comparison is effective for every \(b\), including odd \(b\). If \(3\mid b\), the local theorem at \(\ell=3,\ k=4\) excludes all integral powers of two. Otherwise \(3\nmid g\), and \(C=(g^2-1)/3\) is an integer. Completing the square in the quartic formula yields
\[
    (z^2-C)^2-16Q_{4,b}(p)=4(g^2-1)(g^2-4)/45.
\]
If \(Q_{4,b}(p)=2^{J/b}\), the right side is a nonzero integer \(D\). Beukers's bound gives \(J/b+4<435+10\log_2 D\). Thus quartic degree admits an explicit comparison in this final case as well. The remaining degrees for which the general largest-prime-factor argument may be needed are powers of two at least eight with **odd** \(b\) not settled by the local-prime criteria. [F. Beukers, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf)

The verification program independently extracts coefficients using \(bAS'=A'S\), tests the negative tails and their missing \(X^{-1}\) term, computes divided differences by series division, and checks the degree-four formulas over signed integer arguments. [Source](verify-even-terminal-doubling.cjs) · [Replay output](even-terminal-doubling.json)
