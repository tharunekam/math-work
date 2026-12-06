# The marked square class on all 1,483 resonant curves

For every eligible pair with odd \(3\le h\le51\) and \(2\le T\le50{,}000\), the only positive integral input in the square class of the prescribed input \(h^2\) is \(h^2\) itself. Its squarefree parts are \((1,\operatorname{sf}(A),\operatorname{sf}(A))\) on the three factors with coefficients \(A,E,C\). The separate binary-square class consists of the two adjacent positive inputs by AllCatalogBinary.md. Since \(A=(T^2-1)/h^2\) cannot be a square, these two classes are distinct. The regular mark lies in another class; the present two classifications account for exactly three of the four prescribed positive inputs on each curve.

The earlier FixedHeightClass.md covers every one of the 201 pairs with \(h=5,7\). The companion ledger adds all 1,235 cases with \(h=3\), and all 47 cases with \(9\le h\le51\). Its 1,282 rows use 16,354 reduced representatives of the first norm equation in total, at most 189 for one curve. Every modular run reached the stated exponent cutoff. The largest required stage of the least common multiple was 1,361, for \((h,T)=(51,5203)\).

For the 1,235 small-height rows, the companion uses the older, more generous bound in FixedHeightClass.md. For the other 47 it uses the linear-in-\(C\) bound proved below. When introducing a prime factor \(l\) into the exponent modulus \(M\), it may test additional small primes \(p=q l\pm1\) with \(q\mid M\). It verifies that \(p\) is prime, that the Pell radicand \(D_1\) and the square-class multipliers are nonzero modulo \(p\), and that \(p-(D_1/p)=ql\). Thus the norm-one unit in the finite quadratic algebra has order dividing \(ql\mid Ml\). The conditions therefore apply to each exact lifted residue. Streaming the lifts through the tests in blocks preserves the entire solution set and controls memory. All finite-field products fit the exact integer range of binary64: the largest selected prime is below 50,000,002, and a quadratic-algebra coordinate uses at most two products smaller than \(p^2\) after modular reduction.

Run `node verify-fixed-height-class.mjs` for the earlier 201 rows and compare with `fixed-height-class.json`. Run `node verify-catalog-fixed-classes.mjs` for the 1,282-row extension. Each row reports its height and parameter, number of reduced representatives, final least-common-multiple stage, and the representative and exponent producing the unique positive input.

## A regulator bound for any prescribed square class

Let \(0<a,b,c\le C\) be three distinct positive integers, in any order. Fix the positive squarefree parts \(d_a,d_b,d_c\) of the three values \(1+ax,1+bx,1+cx\), with \(d_a d_b d_c\) a square. Set \(D_1=\operatorname{sf}(ab d_c)\) and \(D_2=\operatorname{sf}(ac d_b)\). Assume \(D_1,D_2>1\) are distinct. Write \(D=\max(D_1,D_2)\) and \(L=4\,\mathrm{digits}(\max(C,D))+10\). On **every reduced positive orbit** for the first pair, every positive integral solution has fundamental-unit exponent
\[
 n < 10^{24}D L^4 .
\]
This is an effective bound using one computed quadratic unit. It applies even if the logarithm of the other unit is large. The previous W122 bound in SingleOrbitExponentBound.md applies independently.

For the first pair put \(u_1=2abx+a+b\), \(K_1=|a-b|\); use \(c\) in place of \(b\) to define \(u_2,K_2\). The squarefree part of \(u_i^2-K_i^2\) is \(D_i\), so \(z_i=u_i+v_i\sqrt{D_i}\) has positive integral coefficients and norm \(K_i^2\). If a pair has \(D_i=1\), the integer factorization \((u_i-v_i)(u_i+v_i)=K_i^2\) already bounds \(u_i\le K_i^2\). If two pair fields coincide, the third pair has squarefree part one. These observations cover the complementary possibilities.

Let \(\eta>1\) generate the full-ring unit group of \(\mathbb Q(\sqrt t)\) modulo sign for squarefree \(t\ge2\), and let \(\Delta\le4t\) be the field discriminant. The quadratic class-number formula gives \(2h_K\log\eta=\sqrt\Delta L(1,\chi_\Delta)\). The absolute contribution of the first \(\Delta\) terms is at most \(1+\log\Delta\). For the remaining sum, zero mean over each full period bounds the absolute incomplete sums starting at \(\Delta+1\) by \(\Delta\). Partial summation bounds the tail by one. When \(\mathbb Z[\sqrt t]\) has index two, the invertible elements of the full ring modulo two form a group of order one or three. Thus a power of \(\eta\) of exponent at most three lies in \(1+2\mathcal O_K\subset\mathbb Z[\sqrt t]\). Squaring if necessary gives norm one. For the fundamental positive norm-one unit \(\varepsilon_t\) of this order,
\[
 1<\log\varepsilon_t\le 3\sqrt\Delta(\log\Delta+2)\le32\sqrt D\,L=:R
\]
when \(t\le D\). The strict lower bound follows from the integral expansion \(u+v\sqrt t\), \(u\ge2,v\ge1\). [Quadratic class-number formula, page 19](https://people.reed.edu/~jerry/361/lectures/rqunits.pdf#page=19)

Choose \(\lambda_i=z_i\varepsilon_i^{-m_i}\in[K_i,K_i\varepsilon_i)\), where \(m_i\ge0\), and write \(n=m_1,m=m_2\). Conjugation gives \(h(\lambda_i)\le\log C+\log\varepsilon_i\). The identities \(c u_1-bu_2=a(c-b)\), \(z_i+K_i^2/z_i=2u_i\) and \(z_1/(2C)\le z_2\le2Cz_1\) imply
\[
 0<\left|\frac{c\lambda_1}{b\lambda_2}\varepsilon_1^n\varepsilon_2^{-m}-1\right|
 \le 8C^4\varepsilon_1^{-n},\qquad m\le 2R(n+2).
\]
For the middle inequalities compare the two affine functions \(u_i(x)\): both their slope and constant-term ratios are between \(C^{-1}\) and \(C\). Nonvanishing follows because the intersection of the two distinct quadratic fields is rational while both \(v_i\) are positive.

Apply the positive-real three-logarithm estimate and constants of AllCatalogBinary.md in the degree-four compositum, omitting any term with zero exponent or base one. Valid height parameters for \(c\lambda_1/(b\lambda_2),\varepsilon_1,\varepsilon_2\) are \(12R,4\log\varepsilon_1,4R\). Dividing by \(\log\varepsilon_1\) yields
\[
 n < 4L+2\cdot10^{15}R^2(1+\log(2R(n+2))) .
\]
At \(n_0=10^{24}DL^4\), \(1+\log(2R(n_0+2))<15L\); the right side is less than \(n_0\) and its ratio to \(n\) decreases thereafter. This proves the claimed bound. Each prime of \(d_c\) divides either \(c-a\) or \(c-b\), since the whole cubic product is square. Thus \(D_i<C^4\) even without the class-specific factorization.

For the fixed-height square class of the resonant family the two fields are \(\operatorname{sf}(E)\) and \(\operatorname{sf}(C)\), both at most \(C\). In that application the simple integer cutoff is \(10^{24}C(4\,\mathrm{digits}(C)+10)^4\).

W122 supplied the balanced norm representatives, the earlier single-orbit bound and its exponent sieve. W100 obtained the order-unit regulator refinement and the new fixed-class computations. W122 independently audited the class-number and conductor-two steps.
