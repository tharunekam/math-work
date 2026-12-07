# An obstruction to parametrizing two final singleton primes

Consider a fixed nonempty initial block \(P=p^a\) with decimal code \(C=pD(a)+a\), where \(D(a)\) is the least power of ten strictly above \(a\). Let the two larger primes \(r,q\) have exponent one and respectively \(j,j+k\) digits, for fixed \(k\ge0\). Fix any positive integer \(d\).

**Theorem.** No fixed pair of rational functions over \(\mathbb Q\), evaluated at \(X=10^{j/d}\), can give the two integer primes \(r,q\) in an original fixed point for infinitely many \(j\). The result holds even if the primality of the two larger entries is relaxed to integral values of the specified widths. An individual pair or a family with varying prefix or varying digit gap remains possible.

Put \(x=10^j\) and \(H=10^k\). Direct expansion of the original decimal equation gives
\[
 (Pr-10)(Pq-100Hx)=K(x),\qquad
 K(x)=100PCHx^2+(10P+1000)Hx+P.
\]
The terminal digit of an original fixed point is one; consequently \(P\) is coprime to ten. In the relaxed version this remains an explicit necessary condition on the original digit equation.

It suffices to consider polynomials. If \(f(X)\in\mathbb Q(X)\) takes integral values at infinitely many of these arguments, restrict \(j\) to one residue \(u\bmod d\), set \(\lambda=10^{u/d}\) and \(Y=10^{(j-u)/d}\). Every Galois conjugate of \(f(\lambda Y)\) agrees with it on infinitely many integer \(Y\), so \(f(\lambda Y)\in\mathbb Q(Y)\). A rational function over \(\mathbb Q\) taking integer values at infinitely many integers is polynomial: for coprime integral numerator and denominator there is a nonzero integer in their polynomial ideal, so every denominator value at such a point divides that fixed integer. Thus the denominator must be constant. On substituting back, \(f(X)\) is a polynomial as well.

The degrees of \(r(X),q(X)\) must both equal \(d\) by the fixed digit ranges. Writing their leading coefficients as \(\alpha,\beta H\) gives \(1/10\le\alpha,\beta\le1\) and
\[
 P\alpha\beta=100(C+\alpha).
\]
In particular \(100C<P\le10000(C+1)\). A single prime with exponent one fails the lower inequality. For \(a\ge2\), \(D(a)\le10a\) and \(a+1\le pa\) give \(p^{a-1}\le110000a\) and \(p\le220000\). The latter follows by monotonicity of \(p^{a-1}/a\). Both factors displayed above have positive degree: the first has degree \(d\), and their product has degree \(2d\).

## The quadratic discriminant

A rational square discriminant requires the nonnegative integer
\[
 H^2(P+100)^2-4HP^2C
\]
to be a square. Writing its square root as \(H(P+100)-t\) gives \(0<t<4PC\) by rationalizing the difference. Furthermore \(t^2=H(2(P+100)t-4P^2C)\) with positive integral second factor, giving \(H<(4PC)^2\). This makes the gap search finite. Two independent integer programs found exactly 9,499 admissible pure prime powers and checked all 293,653 offsets below that bound. No discriminant was a square. Thus \(K\) is irreducible for every admissible fixed pure prefix and every gap.

## Power substitutions

Let \(\theta\) be a root in the quadratic field \(E\). Its rational norm is \(1/(100CH)\), a positive rational. For each \(C\), compute the gcd of \(v_2(C)-v_5(C)\) and all \(v_\ell(C)\) for primes \(\ell\ne2,5\), taking absolute values. For 9,497 rows this gcd equals one, which rules out any nontrivial prime power for that norm for every gap. In the other two rows the gcd equals three:
\[
 (p,a,C)=(11059,2,48^3),\qquad(68147,2,88^3).
\]
A rational cube norm is possible only for \(k\equiv1\bmod3\). There is no square norm in any row for any gap.

For each exceptional row and each such gap, the certificate selects a prime \(s\) with \(10^{21}=1\bmod s\). The leading and constant coefficients and the discriminant of \(K\) are units at \(s\). In \(\mathbb F_s[T]/(K)\) it verifies \(T^{(s^2-1)/3}\ne1\). The first row uses \(s=37\) throughout. The other row uses \(s=1933,43,4649\), covering the seven residues of \(k\bmod21\). A second implementation constructs individual roots in \(\mathbb F_s\) or its quadratic extension and verifies their powers directly.

If \(\gamma^3=\theta\) in \(E\), then \(\gamma\) is integral at \(s\). To see its coordinates in the basis \(1,\theta\) are \(s\)-integral, use the two integral traces of \(\gamma\) and \(\theta\gamma\), and invert the trace matrix, whose determinant is a unit by separability of the reduction. Thus \(\gamma\) reduces to a unit of the displayed residue algebra, a product of finite fields of degree at most two. Every such unit has \((s^2-1)\)-st power one, contradicting the recorded calculation. This excludes cubes also in these last cases.

We now show \(K(X^d)\) is irreducible for every positive \(d\). Inductively assume \(K(X^h)\) irreducible and take a root \(\eta\) with \(\eta^h=\theta\). The degree of \(\mathbb Q(\eta)\) over \(E\) is \(h\) and the relative norm of \(\eta\) is \((-1)^{h+1}\theta\). For every odd prime \(t\), \(\eta\) cannot be a \(t\)-th power, since its norm would make \(\theta\) a \(t\)-th power in \(E\). For \(t=2\) its norm down to \(\mathbb Q\) is \(1/(100CH)\), already shown nonsquare. Therefore \(Z^t-\eta\) is irreducible: a root of degree \(b<t\) would give a \(t\)-th power equal to \(\eta^b\) on taking its norm. Bézout's identity and \(\gcd(b,t)=1\) would then make \(\eta\) a \(t\)-th power. The tower law proves irreducibility at \(ht\), establishing the induction.

The displayed shifted product would factor \(K(X^d)\) into two nonconstant polynomials. This contradiction proves the assertion. The argument and arithmetic certificates here are ordinary mathematics; this file makes no Lean-kernel claim.

## Extension to arbitrary fixed preceding cofactors through 100 million

The same irreducibility conclusion holds with any nonempty preceding factorization whose product \(P\) is at most 100 million. One computation trial-factors the entire set of 39,999,999 odd positive cofactors above one that are coprime to ten. A second enumerates the powerful part \(U\), comprising exactly the prime powers of exponent at least two, and appends any allowed square-free singleton part. The two independently ordered lists agree in all 1,985 admissible cofactors and their full decimal encodings.

For this second enumeration let \(s\) be the number of distinct primes in the complete cofactor. Its first block exceeds ten times its prime and every subsequent block multiplies the preceding contribution by at least ten times the new prime. Hence \(C\ge10^s\operatorname{rad}(P)\). The necessary lower bound \(100C<P\) gives \(U/\operatorname{rad}(U)>100\cdot10^s\), so singleton extensions can stop exactly at the corresponding prime-count threshold. When at least one singleton can be appended, \(U>30000\), giving the finite cap for the sieve of allowed singleton primes.

The 1,985 rows contribute 51,653 gap tests and no square discriminants. Only \(P=453789=3^3 7^5,\ C=3375=15^3\) has a norm-exponent gcd greater than one. It is three, with the same residual cube condition \(k\equiv1\bmod3\). Primes 239, 1933 and 2689 cover all fourteen such classes modulo 42; two distinct finite-field implementations verify the noncube at every class. All other rows are covered by their rational norm. The same field tower and rational-function argument in the pure-prefix proof now applies.
