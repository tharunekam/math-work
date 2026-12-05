# Every positive rational exponent with gap of 2-adic valuation two

Let $1<a<b$ be odd coprime integers with $v_2(b-a)=2$. For $n=2m$, $q=2^m$ and $\gcd(ab,q^2-1)=1$, every power exponent $a/b$ modulo $q^2-1$ has differential uniformity at least six whenever

$$q\ge7[a(b-1)]^3.$$

The same holds for the reciprocal and Frobenius rotations. The family $a=1$ contains Gold and Kasami powers. Write $b=a+4r$ with $r$ odd and $h=2r$. The folded cover $F(z)$ of degree $K=a(b-1)/2$ appears in the [isolated-cycle proof](POSITIVE-ISOLATED-CYCLE.md). If $5\nmid a$, its isolated-cycle theorem applies since $a$ is already prime to two and three. Assume $5\mid a$.

## The derivative value one

The distinguished point $z=0$ has index $a$. For any other ramified point above one, $w=\alpha\in\mu_r\setminus\{1\}$, $\beta=\alpha^a$, and $\beta+1\in\mu_r$. Put $w=\alpha(1+u)$, $v=\beta/(1+\beta)$, $C=1+w^a$, $D=1+w^b$. Then $F=C^{4r}(C/D)^a$ and $D-C=\beta u^4+O(u^5)$. After division by its constant term, the coefficient of $u^4$ in $F$ is $v^4+v$, and all lower nonconstant coefficients vanish. Its logarithmic derivative has exact order four. The ramification index is $4$ if $v\notin\mathbb F_4$ and $5$ if $v\in\mathbb F_4$. The second case occurs precisely for the two nontrivial cube roots $\beta$, reciprocal and giving the single folded point $z=1$. It occurs exactly when $3\mid r$, since raising to $a$ permutes $\mu_r$. If $3\nmid r$, all minor clusters have size at most four, and their permutation groups have orders prime to $a$. The isolated-cycle proof applies with $\mathfrak S_4$ as the group bound.

Assume $3\mid r$. The index is $5$ at $z=1$, is $a$ at $z=0$, and every other index above one is one or four. For any nontrivial inner degree $f<b$ the zero-fibre argument in the [isolated-cycle proof](POSITIVE-ISOLATED-CYCLE.md) gives $f\mid h$ and $f\mid(a-1)/2$. If the inner fibre containing $z=0$ were a singleton, $f$ would divide $a$, an impossibility. Otherwise the outer index divides both $a$ and another index and exceeds one since $a>f$. Its only possibility is five. The fibre then contains $z=0$ and exactly one more point $z=1$, giving $f=a/5+1$. With $a=5c$, $f=c+1$ is even and $f\mid(5c-1)/2$ implies $f\mid6$. Thus $(a,f)=(5,2)$ or $(25,6)$.

For $a=25$, the unique inner fibre at infinity makes the inner map a polynomial after choosing a coordinate on its rational intermediate curve (Lüroth's theorem). All finite zeros lie in whole unramified inner fibres. Thus a size-six block would express $M_{25}(z)$, of degree twelve with simple roots, as a quadratic polynomial in an inner sextic. But direct expansion with $z=X^2+X$ gives

$$M_{25}(z)=z^{12}+z^{10}+z^9+z^4+z^2+z+1.$$

The square of a sextic has no odd exponents, and its linear multiple has degree at most six. The $z^9$ coefficient rules this out. For $a=5$, size two forces a degree-two deck involution. The [translation stabilizer calculation](POSITIVE-GAP-FOUR.md) then gives $b=1+2^j$ and $\gcd(2,j)>1$. The condition $\gcd(5,b)=1$ forces $4\mid j$. Outside this one family, treated below, every nontrivial global block has size at least $b$.

## A short support in the wild zero cluster

A minimal global block $B$ containing the $h$-sheet cluster at infinity above zero has primitive stabilizer action, as in the [isolated-cycle proof](POSITIVE-ISOLATED-CYCLE.md). Jordan's theorem gives double transitivity. Write $k=|B|\ge b=a+4r$. The [local normal form](POSITIVE-VALUATION-OBSTRUCTION.md) describes the clustered sheets after the odd tame extension by

$$Z^2+Z=\lambda\theta-c,\qquad \lambda\in\mu_r.$$

Here $\theta$ has a simple pole after extracting the $r$th root of the inverse base parameter. The additional tame extension for the other index-$b$ zero only multiplies that pole order by an odd integer. In this composite tame field, every nonzero $\mathbb F_2$-linear combination of the $\lambda$ gives an odd pole and thus a nonzero Artin–Schreier class. The constant $c$ is an Artin–Schreier difference over the algebraically closed residue field. Artin–Schreier theory identifies the wild translations on these pairs with all $\mathbb F_2$-linear functionals on the span of $\mu_r$, flipping exactly the pairs whose label has functional value one. They fix the other sheets above zero.

Let $d$ be the dimension of this span. It contains $r$ distinct nonzero vectors. A uniform nonzero functional moves an average of

$$2r\frac{2^{d-1}}{2^d-1}=r+\frac{r}{2^d-1}\le r+1$$

sheets. Every nonzero functional moves some sheet, so some nonidentity element supported in $B$ moves at most $r+1$. Let $t$ be the least such positive support size. If $r=3$, $t\le4$ and $k\ge17>1+(t-1)^2$. The single-overlap argument gives a pure 3-cycle. If $r\ge9$ and $t\ge4$, then $4t+6/(t-3)$ is increasing on integer $t\ge4$, and

$$k\ge4r+5>4(r+1)+6/(r-2)\ge4t+6/(t-3).$$

The conditional-mean inequality in the [small-support proof](POSITIVE-JORDAN-BLOCKS.md) contradicts minimality. Thus in this case $t\le3$. The primitive block in either case contains a supported alternating group on at least five sheets. The geometric 3-cycle components then force an ordered triple in every arithmetic Frobenius coset.

## The genuine deck involution for $a=5$ and $b=1+2^{4j}$

Put $W=z^2+z$. Here $M_5=W+1$ and $M_b=1+\sum_{i=0}^{2j-1}W^{4^i}$ by pairing consecutive terms in the binary trace polynomial in $z$. The folded quotient in $W$ has degree $K_0=5(b-1)/4$. Above zero it has the single finite zero $W=1$ of odd index $b$ and infinity of odd index $r=(b-5)/4$. The two index-five points $z=0,1$ above one have the same quotient point $W=0$, unramified in the inner double cover. Every other minor cluster there has size at most four. Quotient inertia consequently supplies a pure 5-cycle.

Any proper nontrivial quotient block has size $f\le K_0/2<b$. Applying the distinct-index argument at zero, infinity is alone in its inner fibre, so $f\mid r$. The other finite zeros come in whole unramified inner fibres of size $f$ since $\gcd(b,r)=1$. There is just one finite zero, proving primitivity. The pure 5-cycle fixes at least three points since $K_0\ge20$. By Jordan's prime-cycle theorem the quotient geometric monodromy contains the alternating group, in particular is doubly transitive. [G. A. Jones, *Primitive permutation groups containing a cycle*, Theorem 1.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BBF3021D8434AD2C0BB0D3D6CE637008/S000497271300049Xa.pdf)

The ordered distinct-pair component with quotient coordinates $W_1,W_2$ is therefore geometrically integral over $\mathbb F_2$. The two lifts $z_i^2+z_i=W_i$ can be imposed simultaneously. In the geometric splitting field the common tame ramification index at zero is $br$. A sheet tending to infinity has pole order $b$ there; a sheet tending to the finite zero is regular. By double transitivity choose places with either tagged sheet alone tending to infinity. Every nonempty sum of tagged $W_i$ then has an odd pole somewhere, so the two classes are independent modulo Artin–Schreier differences. This holds already in the geometric normal closure, hence also in the smaller geometric pair field. Adjoining their lifts has geometric degree four and arithmetic degree at most four, so geometric integrality is preserved.

For all sufficiently large $q$, Hasse–Weil now gives two distinct quotient sheets $W_1,W_2$ with both lifts in $\mathbb F_q$, avoiding branch values, endpoints and poles. Four distinct values $z_1,z_1+1,z_2,z_2+1$ with a common output yield eight actual derivative inputs over $\mathbb F_{q^2}$. This supplies eventual six-input fibres for every parameter in the theorem. The [Fermat prime-descent and genus calculation](POSITIVE-ISOLATED-CYCLE.md) gives the stated cubic uniform bound for six.

The companion `valuation-two-check.py` independently checked 1,134 ramification jets in binary fields, including 42 of index five and 1,092 of index four. It also checked the sextic obstruction polynomial, the first three exceptional quotient identities, 50,000 inner-degree possibilities and the numerical support bounds through $r<1000$.
