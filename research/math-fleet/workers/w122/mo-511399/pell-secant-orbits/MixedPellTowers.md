# Mixed negative-Pell towers in the two-constant condition

The [weighted two-constant construction](WeightedConstants.md) requires positive integers \(U,V\) with
\[
(1+U^2)(1+V^2)(1+UV)\quad\hbox{a square}.
\]
For a positive integer \(X\), put \(\alpha_X=X+\sqrt{X^2+1}\). Let \(H_j(X)\) be the rational part of \(\alpha_X^j\). For every positive odd \(j\),
\[
H_j(X)=\frac{\alpha_X^j-\alpha_X^{-j}}2,\qquad
1+H_j(X)^2=(1+X^2)S_j(X)^2
\]
for a positive integer \(S_j(X)\), by the binomial theorem and the norm \(-1\). The tower with initial trace \(X\) comprises all these \(H_j(X)\).

* For **every** fixed \(X\), the set of initial traces \(Y\) admitting even one pair of positive odd exponents \(j,k\) that passes the square test has natural density zero.
* The set of pairs \((X,Y)\) admitting any such exponents has density zero in growing rectangles with both side lengths tending to infinity.
* For **all 7,135 pairs** \(1\le X<Y\le120\) with distinct squarefree kernels of \(X^2+1,Y^2+1\), the square test fails for every pair of positive odd exponents. The five equal-kernel pairs in this box are outside this finite certificate.

These assertions concern the required seed for the weighted construction. Each tower and pair of towers contains arbitrarily large numbers.

## A local obstruction

Suppose \(p\) is an odd prime with \(v_p(1+Y^2)=1\). For every \(V=H_k(Y)\) with \(k\) positive and odd, \(V^2+1\) has positive odd valuation and \(V^2=-1\bmod p\). If \(1+U^2\not\equiv0\bmod p\), the square test would force \(UV=-1\bmod p\). Squaring gives \(U^2=-1\bmod p\), a contradiction. The argument works just as well with any odd positive valuation of \(1+Y^2\).

## Density of partners at every fixed trace

Let \(\alpha=\alpha_X\), and put \(E=\mathbb Q(\zeta_8,\sqrt{X^2+1})\). This is abelian over \(\mathbb Q\). The positive real square root of \(\alpha\) cannot lie in \(E\). Every conjugate of a real element in an abelian Galois extension of \(\mathbb Q\) is real, since complex conjugation commutes with every automorphism. But \(\alpha\) has negative conjugate \(-1/\alpha\).

The field \(L=E(\sqrt\alpha)\) is Galois over \(\mathbb Q\), since the conjugates of the adjoined element are \(\pm\sqrt\alpha,\pm i/\sqrt\alpha\). The nonidentity automorphism in \({\rm Gal}(L/E)\) is central: it generates a normal subgroup of order two. Its Frobenius conjugacy class gives a positive-density set of primes by [Chebotarev's theorem, Theorem 3.23](https://www.jmilne.org/math/CourseNotes/CFTc.pdf#page=173). Omit the finitely many ramified primes or primes dividing \(2(X^2+1)\). Every remaining prime \(p\) in the class splits in \(E\), has \(p\equiv1\bmod8\), and the reduction of \(\alpha\) in \(\mathbb F_p^\times\) is a nonsquare. Either choice of the radical gives this conclusion.

In the cyclic group of order \(p-1\), a nonsquare has order divisible by the full power of 2 in \(p-1\). Thus the order of \(\alpha^2\) is divisible by four and \(\alpha^{2j}\ne-1\bmod p\) for every odd \(j\). The trace formula gives \(H_j(X)^2+1\ne0\bmod p\). The local obstruction therefore excludes every \(Y\) with \(v_p(Y^2+1)=1\), irrespective of either exponent. There are exactly \(2(p-1)\) such classes modulo \(p^2\): the two simple roots modulo \(p\) each have just one lift to a root modulo \(p^2\).

For any finite collection of these primes the Chinese remainder theorem bounds the upper natural density of possible \(Y\) by the product of \(1-2(p-1)/p^2\). The reciprocal primes in a positive Dirichlet density class have divergent sum, so these products tend to zero. The conclusion holds simultaneously for any finite list of fixed \(X\) by taking the union of the corresponding zero-density exceptional sets.

## Joint density by an elementary residue count

For \(p\equiv5\bmod8\), take any nonzero quadratic residue \(t\bmod p\) and put \(X=(t-t^{-1})/2\bmod p\). The two roots representing \(\alpha_X\) are \(t,-1/t\); both are squares. Their squares have odd order because \(p-1\) has 2-adic valuation two. Also \(t^2\ne-1\), so \(X^2+1\ne0\). Thus \(H_j(X)^2+1\ne0\bmod p\) for every odd \(j\). The involution \(t\mapsto-1/t\) has no fixed point among the nonzero quadratic residues, giving precisely \((p-1)/4\) residues of \(X\).

Together with \(v_p(1+Y^2)=1\) these conditions exclude proportion \((p-1)^2/(2p^3)\) of the residue pairs. For finite products of primes the corresponding rectangle densities follow directly from periodicity and CRT. The reciprocal primes \(p\equiv5\bmod8\) have divergent sum by Dirichlet's theorem, giving joint density zero. This argument for rectangles is separate from the fixed-trace result.

## Every mixed pair of initial traces through 120

| Exclusion | Pairs |
|---|---:|
| Opposite parities | 3600 |
| One odd prime dividing just one squarefree kernel | 2243 |
| Simultaneous index congruences | 1292 |
| Total | 7135 |

Opposite base parities give opposite trace parities at all odd powers, so the product has 2-adic valuation one. For the remaining pairs put \(e=\operatorname{sf}(1+X^2)\), \(f=\operatorname{sf}(1+Y^2)\), and \(D=ef/\gcd(e,f)^2\). The square condition is equivalent to \(1+UV=D Z^2\) for an integer \(Z\).

The [independent checker](verify-mixed-towers.mjs) multiplies pairs in each finite quadratic ring. Its first pass at a ramified prime enumerates the full period of the other trace and checks that no square is \(-1\). For the remaining pairs it verifies the square condition at each modulus in the [certificate](mixed-tower-certificate.json), allowing zero residues. Writing the odd powers as \(2i+1,2j+1\), it retains every compatible pair of residues for \(i,j\) through successive common index moduli. There are 2,003 test-modulus entries over these 1,292 pairs. All residue pairs are eliminated.

Some rows first restrict an odd power to multiples of an odd integer \(h\). For each prime dividing the opposite kernel but not the tower's kernel, the checker enumerates all trace positions \(i\) with \(H_{2i+1}^2=-1\bmod p\). The greatest common divisor of the surviving \(2i+1\) and twice their trace period divides every possible future exponent. Taking the least common multiple across primes justifies the restricted tower. The search on that tower runs over all positive odd multiples of \(h\). The final pair \((35,85)\) uses divisors 1807 and 307 and closes at common index modulus 55,440.

The discovery sieve independently generated traces by the scalar second-order recurrence and used orders in finite norm-one groups for the index restrictions. The checker uses multiplication in the quadratic ring and recomputes the restrictions directly from complete trace periods.

~~~sh
node verify-mixed-towers.mjs
~~~
