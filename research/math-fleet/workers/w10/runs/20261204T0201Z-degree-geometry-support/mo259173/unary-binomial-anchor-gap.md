# The largest possible unary anchor gap

Fix \(m\ge2\), let \(R=\mathbb Z/m\mathbb Z\), and put \(b=m-1\). For \(f:R\to R\), let \(d_u(f)\) be the multilinear degree of the Boolean function on \(b\) bits given by \(T\mapsto f(u+|T|)\), using degree zero for the zero function. Let \(D(f)=\max_u d_u(f)\), the univariate degree in w05's construction. The coefficient of each monomial of size \(k\) is the ordinary forward difference \(\Delta^kf(u)\) for \(0\le k\le b\). The alternating sum called signedFace in the Lean supplement is this coefficient multiplied by \((-1)^k\).

**Theorem.** Let \(m\) be composite and let \(p\) be any prime divisor. For a residue \(x\), let \(\bar x\in\{0,\ldots,m-1\}\) be its integer representative. Define
\[
                 f_p(x)=\binom{\bar x}{p}\pmod m .
\]
Then \(d_0(f_p)=p\), \(D(f_p)=m-1\), and \(\Delta^{m-1}f_p(1)=-m/p\) in \(R\). If \(p\) is the **least** prime divisor of \(m\), the resulting gap \(m-1-p\) is the largest possible value of \(D(f)-d_u(f)\) over every unary function and every anchor. For prime \(m\) the largest gap is zero.

**Proof of the example.** At anchor zero a subset \(T\) of the \(m-1\) bits evaluates to \(\binom{|T|}{p}\) without a cyclic wrap. This counts the \(p\)-subsets \(S\) contained in \(T\). The unique multilinear expansion is therefore exactly the sum of all degree-\(p\) squarefree monomials, each with coefficient one in \(R\). Since \(p\le m/2\le m-2\), these monomials occur and \(d_0(f_p)=p\).

Consider the ordinary integer sequence \(B(j)=\binom jp\) for \(j\ge0\), taking \(\binom jk=0\) for \(j<k\). Pascal's identity gives \(\Delta B(j)=\binom j{p-1}\). Hence \(\Delta^{m-1}B(1)=0\), since \(m-1>p\). The cyclic difference at 1 uses the ordered integer arguments \(1,2,\ldots,m\). The only evaluation that changes on passing to residues is the last one, where \(B(m)\) is replaced by \(B(0)=0\). Its coefficient in the forward difference is \(+1\). Consequently
\[
                  \Delta^{m-1}f_p(1)=-\binom mp\pmod m .
\]

Write \(m=ph\). The identity \(p\binom mp=m\binom{m-1}{p-1}\) gives \(\binom mp=h\binom{m-1}{p-1}\) in the integers. Modulo \(p\), the latter binomial factor is
\[
   \binom{m-1}{p-1}
   \equiv\frac{(-1)(-2)\cdots(-(p-1))}{(p-1)!}
   =(-1)^{p-1}=1 .
\]
The denominator is invertible modulo the prime \(p\), including \(p=2\). Thus \(\binom mp\equiv h\pmod{ph}\), even if \(p^2\mid m\). As \(0<h<m\), the coefficient at anchor 1 is nonzero. Its size \(m-1\) already equals the bit count, giving \(D(f_p)=m-1\). In the Lean signed convention the value at that anchor is \((-1)^m h\). For every even \(m\ge4\), taking \(p=2\) gives \(d_0=2\), \(D=m-1\), and gap \(m-3\).

**Proof of sharpness.** Let \(p\) be the least prime divisor of \(m\), let \(u\) be any anchor, and put \(d=d_u(f)\). Boolean subset inversion gives symmetric coefficients \(a_j=\Delta^j f(u)\) and the Newton expansion
\[
 f(u+t)=\sum_{j=0}^d a_j\binom tj\quad (0\le t<m).
\]
Suppose \(d<p\). For every \(j\le d\), \(j!\) is invertible in \(R\), so the residue-valued polynomial \(x(x-1)\cdots(x-j+1)/j!\) evaluates to \(\binom tj\bmod m\) at \(x=t\bmod m\). The displayed expansion consequently gives a polynomial of degree at most \(d\) on all of \(R\), after translating its argument by \(-u\). At every anchor its substitution into the sum of the Boolean bits is again of degree at most \(d\), including after multilinear reduction. Thus \(D(f)=d\). If \(d\ge p\), then \(D(f)-d\le m-1-p\) by the bit bound. The example attains this bound. When \(m\) is prime, every local degree is at most \(m-1<p=m\), so all anchors have the same degree.

## A direct test for an arbitrary unary function

There is also a dichotomy independent of primality. At any fixed anchor, build the integer-indexed sequence \(P(t)=\sum_{j=0}^d a_j\binom tj\) in \(R\) for every \(t\ge0\). It agrees with \(f(u+t)\) for \(0\le t<m\). If \(P\) is \(m\)-periodic, it agrees on every nonnegative index, so \(\Delta^{d+1}P=0\) implies \(D(f)=d\). If it fails to be \(m\)-periodic, then \(D(f)=m-1\).

For the second assertion it suffices to treat \(d<m-1\). Choose the least \(r\ge0\) such that \(P(m+r)\ne P(r)\). In fact \(r<m\): the defect \(P(m+t)-P(t)\) is annihilated by \(\Delta^{d+1}\). A sequence with this property is determined by its first \(d+1\) values, because the last entry in each recurrence has coefficient one. A nonzero defect must therefore occur at \(r\le d<m\). In the order-\((m-1)\) difference starting at \(u+r+1\), compare the cyclic evaluations with \(P(r+1),\ldots,P(m+r)\). At wrapped arguments \(m+j\) with \(j<r\) the evaluations still agree. At the last argument the discrepancy is \(P(r)-P(m+r)\ne0\), with coefficient one. Since \(\Delta^{m-1}P=0\), the cyclic top difference is nonzero. This proves the dichotomy and produces a witnessing anchor.

This result concerns the unary restriction of the archived all-functions degree. The statements here are ordinary mathematical proofs, without a novelty or publication claim.
