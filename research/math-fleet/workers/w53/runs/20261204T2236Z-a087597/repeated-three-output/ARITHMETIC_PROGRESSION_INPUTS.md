# Repeated-three outputs exclude polynomial input indices on every affine exponent scale

Write \(T_n=n(n+1)/2\). Fix integers \(s\ge1\), \(t\), and a rational polynomial \(P\). There are only finitely many nonnegative integers \(r\), with \(k=sr+t>0\) and \(P(10^r)\) a natural number, for which
\[
 D(T_{P(10^r)})=T_{(10^k-1)/3}.
\]
This includes rational exponents in a fixed finite template after restricting the exponents to an arithmetic progression that clears their denominators. It also holds with a rational function over \(\mathbb Q\) in place of \(P\). The theorem leaves the infinitude question for unrestricted ordinary input indices open. [Original same-scale result and prefix proof](POLYNOMIAL_INPUTS.md)

## The leading digits determine the entire polynomial

If \(P\) is constant the target tends to infinity. Suppose a nonconstant \(P\) works on an infinite sequence. Put \(X=10^r,\ Y=2P+1,\ m=(Y(X)^2-1)/8\), let \(d=\deg Y\) and let \(U>0\) be its leading coefficient. The decimal target has \(k-1\) fives, a six, and \(k-1\) ones. In particular \(m\) has length \(L\ge2k\). Since \(m/X^{2d}\to U^2/8>0\), the offset \(L-2dr\) is a bounded integer. Pass to a fixed offset \(\ell\) and fixed leading digit \(a\). Necessarily \(d\ge s\).

Let \(b=a+5\) for \(a\le4\), and \(b=a-5\) otherwise. The prefix lemma gives
\[
 m=\frac{a}{9}10^L+\frac{b-a}{99}10^{2k}+O(10^k).
\]
Consequently, with \(A=8a10^\ell/9\) and \(B=8(b-a)10^{2t}/99\),
\[
 Y(X)^2=AX^{2d}+BX^{2s}+O(X^s).
\]
Here \(v_{11}(A)=0\) and \(v_{11}(B)=-1\), since \(b-a=\pm5\). If \(d=s\), coefficient comparison gives \(U^2=A+B\), which has 11-adic valuation \(-1\), an impossibility.

Assume \(d>s\). We have \(U^2=A\); thus \(a\) is one of \(2,5,8\), since these are exactly the digits for which \(8a10^\ell\) can be a rational square. In particular \(v_{11}(U)=0\). Put \(m_*=2(d-s)\) and \(C=B/A=(b-a)10^{2t-\ell}/(11a)\). On the infinite sequence of \(X\) under consideration,
\[
Y(X)-UX^d(1+CX^{-m_*})^{1/2}=O(X^{s-d})=o(1),
\]
using the positive real square root and division by the sum of the two leading-size quantities. The polynomial part of the square-root expression differs from that expression by \(o(1)\) as well. A polynomial that tends to zero along an unbounded sequence is zero. Therefore
\[
Y(X)=U\sum_{j=0}^{J}{1/2\choose j}C^j X^{d-jm_*},
\qquad J=\lfloor d/m_*\rfloor.
\]
The integer \(Y(10^r)=2P(10^r)+1\) is odd at each solution. Since \(Y(10^r)\to Y(0)\) in \(\mathbb Q_2\), \(Y(0)\) is a 2-adic unit. The constant term is therefore present, so \(d=Jm_*\) and \(J\ge1\). For \(J=1\) the constant term \(UC/2\) has 11-adic valuation \(-1\), whereas \(U10^{rd}\) has valuation zero. Their sum cannot be an integer.

## A forbidden pair of low digits for every \(J\ge2\)

For \(J\ge1\) use the Catalan integer \(\mathrm{Cat}_{J-1}=\binom{2J-2}{J-1}/J\). The constant term of the forced expansion is
\[
Y(0)=U\,(-1)^{J-1}2^{1-2J}\mathrm{Cat}_{J-1}\,C^J.
\]
For \(J\ge2\), \(\mathrm{Cat}_{J-1}\le4^{J-1}<11^{J-1}\), so \(v_{11}(Y(0))\le-2\). Write \(M(X)=(Y(X)^2-1)/8\) and \(M(0)=N/D\) in lowest terms with \(D>0\). Both \(M(10^r)\) and \(Y(10^r)\) are integers at every solution. Convergence at 2 and 5 makes \(M(0)\) integral at both primes. Also, \(U^2=8a10^\ell/9\) gives \(v_3(U)=-1\), and \(C\) is a 3-adic unit. Only \(2,3,5,11\) can appear in the denominator of \(Y(0)\). We conclude that
\[
 D=q11^E,\qquad q\mid9,\qquad E=-2v_{11}(Y(0))\ge4.
\]

For each fixed \(H\), the last \(H\) digits of \(M(10^r)\) agree for all sufficiently large solutions with the residue of \(N/D\) modulo \(10^H\). Indeed the polynomial difference \(M(10^r)-M(0)\) tends to zero in \(\mathbb Q_2\) and \(\mathbb Q_5\). The final \(k-1\) difference digits are ones, so all consecutive pairs in these limiting low digits would have to differ by one.

We show that every rational number with reduced denominator \(q11^E\), \(q\mid9,\ E\ge3\), has a pair of consecutive zero digits arbitrarily far out in its compatible low residues. Set \(N_0=N\) and choose \(z_j\in\{0,\ldots,9\}\) so that
\[
N_{j+1}=(N_j-Dz_j)/10
\]
is an integer. These \(z_j\), from least to most significant, give the residues of \(N/D\). The identity
\[
N_j=10^{-j}\left(N-D\sum_{i<j}z_i10^i\right)
\]
shows that for sufficiently large \(j\), \(N_j\) lies in \([-D,0]\); the estimates are \(-D+(N+D)10^{-j}\le N_j\le N10^{-j}\), and \(N_j\) is an integer. Since \(N_j\equiv10^{-j}N\bmod D\) is a unit, in fact \(-D<N_j<0\).

The powers of 100 modulo \(D\) fill the subgroup of units congruent to one modulo \(11q\). Indeed \(100\equiv1\bmod 11q\), and \(v_{11}(100^{11^h}-1)=h+1\) by induction using the binomial theorem. Thus the order modulo \(11^E\) is \(11^{E-1}\), which equals the number of residue classes modulo \(D\) equal to one modulo \(11q\). Starting from any sufficiently large \(j\), the \(N_{j+2i}\) therefore visit every representative in \((-D,0)\) congruent to \(N_j\) modulo \(11q\). Since \(\gcd(100,11q)=1\), the Chinese remainder theorem supplies a member of that congruence class divisible by 100 in every interval of length \(1100q\). We have \(D>1100q\) because \(E\ge3\). At a visited representative divisible by 100, the current digit and the following digit are both zero. This contradicts the required unit differences and proves the theorem.

Finally, if a rational function \(R\in\mathbb Q(X)\) takes integral values at infinitely many \(10^r\), divide it as \(R=P+S\) with \(P\in\mathbb Q[X]\) and \(S(X)\to0\) at infinity. The difference \(R(10^r)-P(10^r)\) at those exponents has denominator dividing a fixed integer and tends to zero. It must vanish eventually, forcing \(S=0\). Thus rational-function input templates add no infinite cases.

[Independent long-division and binomial-coefficient checks](check_progression.py) · [Recorded controls](progression-controls.json). The finite digit checks cover every residue orbit for \(q=1,3,9\) at \(E=3,4\), and the exact coefficient identities are replayed through \(J=200\).

## Arbitrary input indices with a long leading run

**Corollary.** For every fixed \(\varepsilon>0\), there are only finitely many solutions with arbitrary ordinary triangular input \(T_n\), prescribed output \(T_{(10^k-1)/3}\), and input length \(L\ge(2+\varepsilon)k\). Thus any infinite sequence of strictly increasing successful \(k\) must have \(L=2k+o(k)\).

Suppose first that \(k\to\infty\) along an infinite set of such solutions. Fix the leading digit \(a\) and the parity \(L=2l+r_0\). Write \(p=l-k\), so \(p\to\infty\) and \(p\ge c l\) for some \(c>0\) and all large solutions. For \(y=2n+1\), the prefix estimate gives
\[
 y^2=A10^{2l}+B10^{2k}+O(10^k),\qquad A=8a10^{r_0}/9,\quad B=8(b-a)/99 .
\]
Take the positive square root. For each fixed \(N\), expansion at the real place yields
\[
 \left|y-\sqrt A\sum_{j=0}^{N-1}{1/2\choose j}(B/A)^j10^{l-2jp}\right|
 \ll_N 10^{-p}+10^{l-2Np}.
\]
The first term bounds the effect of the \(O(10^k)\) error in the square, since its root is of order \(10^l\). Choose \(N\) so that \(2Np\ge l+p\) eventually. The displayed absolute error is exponentially small in \(l\).

Apply the \(p\)-adic Subspace Theorem to the vector consisting of \(y\) and the \(N\) rational \(\{2,5\}\)-units \(10^{l-2jp}\). At infinity replace the \(y\)-coordinate by the displayed approximation error as a linear form. At two and five keep all coordinate forms. The coefficient of \(y\) is one, ensuring local linear independence. Each monomial has product of absolute values one at these three places, and \(|y|_2|y|_5\le1\). The full product of linear forms is therefore \(O_N(10^{-p})\). For the primitive-integer version of the theorem, clear powers of ten from the denominators and divide the coordinate gcd. The gcd is supported at two and five because every monomial is a \(\{2,5\}\)-unit. The resulting common scaling is a rational \(\{2,5\}\)-unit, preserving the full product. The primitive height is at most \(10^{C_Nl}\) for a fixed \(C_N\). Thus the product is smaller than a fixed negative power of height for all large solutions. [Schlickewei's theorem, in Evertse's Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

On an infinite subsequence there is a fixed nontrivial rational linear relation. A relation involving only monomials would give a nonzero polynomial in \(10^{-2p}\) vanishing for infinitely many distinct \(p\), which is impossible. Thus
\[
 y=\sum_{j=0}^{J}c_j10^{l-2jp},\qquad c_j\in\mathbb Q,\quad c_J\ne0 .
\]
For large \(p\) the \(J\)-term has strictly smallest valuation at 2 among nonzero terms. Oddness of \(y\) gives \(l-2Jp=-v_2(c_J)=c_0'\) exactly. We have \(J\ge1\) since \(l\to\infty\). Hence \(k=(2J-1)p+c_0'\) and
\[
 y=10^{c_0'}\sum_{j=0}^{J}c_j(10^p)^{2(J-j)} .
\]
This gives a fixed rational-polynomial input index \(n=(y-1)/2\) on an affine progression for the output exponent, contradicting the theorem above. For bounded \(k\) only finitely many triangular inputs realize each fixed output, by the [fixed-output finiteness result](../formal/FIXED_OUTPUT.md). This proves the corollary.
