# Which generators can fail to give one additional empty site?

Let \(q\ge3\) be a prime power, \(M=q^2-1\), \(x\) a primitive element of \(\mathbb F_{q^2}\), \(y=x^q\), \(t=x+y\), and \(n=xy\). An arc of \(2q-1\) empty sites exists for the Bose ruler in this generator unless
$$
t^3-5nt+n+n^2=0. \tag{1}
$$
The equation is necessary for failure. Some generators on the curve still give longer empty arcs.

Every affine line in the quadratic Bose construction can be written as \(\operatorname{Tr}(\kappa z)=1\) for some nonzero \(\kappa\), by nondegeneracy of the finite-field trace pairing. Since \(\kappa\) just changes the starting phase, take \(\kappa=1\). Set \(L=2q-1\) and form
$$
P(X)=\prod_{i=0}^{L-1}(1-x^i X-y^i X^q).
$$
At a field element \(X\ne0\), this product vanishes precisely when one of the \(L\) consecutive phases has trace one. Its average over the multiplicative group, computed in the finite field, equals the sum of its coefficients at multiples of \(M\).

The only possible positive such exponent is \(M\), obtained by using \(q-1\) factors of each positive degree and omitting one index. Indeed, writing an exponent as \(j+qk\) with \(j+k\le2q-1\), the degree bound \(q(2q-1)<2M\) holds for \(q>2\). For exponent \(M\), the solution with smallest \(j+k\) has \(j=k=q-1\), and the next possible sum is \(3q-3>2q-1\).

Write \(w=y/x\), of order \(q+1\), and \(m=q-2\). Only the three omitted indices \(m,m+1,m+2\) can contribute. To see this, factor out \(x^i\) for each used index and pick out \(Z^{q-1}\) from the products of \(1+w^iZ\). Removing an index with duplicated direction leaves all \(q+1\) directions. Their product is \(1-(-Z)^{q+1}\), and the remaining degree is \(q-3\). For a singly represented direction \(i\in U=\{m,m+1,m+2\}\), the degree-\((q-1)\) coefficient after its removal is
$$
(-w^i)^{q-1}\!\prod_{j=0}^{q-3}(1-w^{j-i})
=\frac{1}{\prod_{j\in U\setminus\{i\}}(w^i-w^j)} .
$$
Here the first formula follows by division by \(1+w^i Z\) in degrees below \(q+1\). The product of all \(1-w^{j-i}\) for \(j\ne i\) modulo \(q+1\) equals \(q+1=1\) in the field. Also \((w^i)^{q-1}=w^{-2i}\) and \((-1)^{q-1}=1\).

For \(S=L(L-1)/2\) and \(z=x^{-1}\), it follows that
$$
[X^M]P=x^{S-m}w^{-2m}
\frac{(z-1)(z-w)}{(w^2-1)(w^2-w)} .
$$
The rational factor is the leading coefficient in the degree-two interpolation through \((1,1),(w,z),(w^2,z^2)\). As a polynomial in \(z\) it vanishes at \(1,w\), and its \(z^2\) coefficient is \(1/((w^2-1)(w^2-w))\). The sign from the \(2q-2\) used factors is positive. Using \(x^M=w^{q+1}=1\) gives \(x^{S-m}w^{-2m}=x^{2q-1}\). Substituting \(y=x^q\) now gives
$$
[X^M]P=
\frac{xy(1-x)(1-y)}{(x+y)(y-x)^2}
=\frac{n(1-t+n)}{t(t^2-4n)} .
$$
The denominator is nonzero because \(w\) has order greater than two. The constant coefficient of \(P\) is one, so a cover of every nonzero phase requires \(1+[X^M]P=0\), exactly (1).

**Choosing the generator.** In the coset \(xF^\times\), multiplying \(x\) by \(c\in F^\times\) turns (1) into
$$
c^2\bigl(n^2c^2+(t^3-5nt)c+n\bigr)=0 .
$$
At most two scalars satisfy it. There are \(\gcd(q-1,q+1)\varphi(q-1)\) primitive elements in this coset. Indeed their exponents are \(1+(q+1)j\) for \(0\le j<q-1\). These are all coprime to \(q+1\) and reduce modulo \(q-1\) to each residue congruent to one modulo the gcd, equally often. The gcd is one or two, so all units modulo \(q-1\) are among these residues. For every odd \(q\ge5\), the displayed count is at least four. For even \(q\ge8\), \(q-1\) is odd and at least seven, so \(1,2,q-3,q-2\) already give four distinct units modulo \(q-1\).

Consequently, for every prime power \(q\ge5\), some generator yields \(q\) Sidon marks in \(M-(2q-1)=(q-1)^2-1\) consecutive integer sites. At \(q=4\), the marks \(1,2,5,7\) have all six positive differences distinct and lie in eight sites. Thus
$$
h\bigl((q-1)^2-1\bigr)\ge q\qquad(q\ge4 \text{ a prime power}).
$$
This is a constant-scale gain over the square root. The attached verifier checks the calculated finite-field mean against every actual translated product for every generator at nine odd primes.
