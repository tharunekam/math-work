# A dimension obstruction for nested finite-field moment curves

The cubic moment curve gives large finite sets with unique triple sums in a three-dimensional vector space over a finite field of characteristic greater than three. Could one retain its critical density at every scale by using a nested sequence of finite-field parameter spaces and a single choice of digits? The following obstruction applies even when each successive parameter space adds just one basis vector and all three output coordinates can be mixed linearly before selecting digits.

## Field growth in a flag

Let `F` be a finite field of size `q` and characteristic greater than three. Let `L/F` be algebraic and let

\[
 1\in W_1\subset W_2\subset\cdots\subset L,\qquad \dim_F W_n=n.
\]

Write \(S_n=\operatorname{span}_F\{uv:u,v\in W_n\}\) and \(T_n=\operatorname{span}_F\{uvw:u,v,w\in W_n\}\). Infinitely many indices \(n\) satisfy

\[
 \dim S_n\ge 2n-2,\qquad \dim T_n\ge 2n-2.
\]

Indeed, \(K_n=F(W_n)\) is a finite field extension for each \(n\). The chain of these fields changes infinitely often, since otherwise every \(W_n\) would lie in a single finite-dimensional space. At a change choose \(x\in W_n\setminus K_{n-1}\). Since \(1\in W_n\), the two spaces \(W_{n-1}\) and \(xW_{n-1}\) belong to \(S_n\). They intersect only in zero, since \(xv=u\) for \(v\ne0\) and \(u,v\in K_{n-1}\) would imply \(x=u/v\in K_{n-1}\). Multiplication by \(x\) is injective. This proves the bound for \(S_n\), and \(S_n\subseteq T_n\) gives the other bound.

## The joint three-coordinate bound

Write \(M_n=\{(u,u^2,u^3):u\in W_n\}\). Then

\[
 \operatorname{span}_F M_n=W_n\oplus S_n\oplus T_n\quad\text{inside }L^3.
\]

For each fixed \(u\), take the three points with parameters \(u,2u,3u\). The matrix of coefficients on the three coordinate vectors has rows \((j,j^2,j^3)\), \(j=1,2,3\). Its determinant is \(12\), which is invertible in the stated characteristic. Hence the linear span contains \((u,0,0),(0,u^2,0),(0,0,u^3)\) separately. The identity \(2uv=(u+v)^2-u^2-v^2\) shows that the square coordinates span \(S_n\). For the cubic coordinates use

\[
6uvw=(u+v+w)^3-(u+v)^3-(u+w)^3-(v+w)^3+u^3+v^3+w^3.
\]

The reverse inclusion follows from the definitions. Thus at every change of field

\[
 \boxed{\dim_F \operatorname{span}_F M_n\ge 5n-4.}
\]

This bound applies after every injective linear transformation of the joint ambient space. For context, the finite moment-curve sets have the \(B_3\) property in the additive group of \(L^3\): equality of three moment-vector sums equates the first three power sums, which determine the three elementary symmetric functions by Newton's identities. The triples are therefore roots, with multiplicity, of the same monic cubic.

## Consequence for fixed-digit embeddings

Suppose an injective \(F\)-linear map sends the span of the union of these curves into the space of finitely supported digit vectors over \(F\). Use a fixed bijection \(F\to\{0,\ldots,q-1\}\) that sends zero to zero and interpret the resulting digit string as an ordinary base-\(q\) integer, with position zero least significant. If every encoded point of \(M_n\) had value less than \(q^m\), the **entire span** of its digit vectors would lie in the first \(m\) coordinates. At a change of field the maximum encoded value \(X_n\) must therefore satisfy

\[
 X_n\ge q^{5n-5}.
\]

If the layers are ordered so that all parameters outside \(W_n\) encode to integers larger than \(X_n\), the positive counting function at \(X_n\) is at most \(q^n\). The quotient by \(X_n^{1/3}\) is then at most \(q^{(5-2n)/3}\) along infinitely many \(n\), proving zero lower limit for this construction. Without the ordering assumption the dimension bound still rules out fitting **every entire prefix** into \([0,Cq^{3n}]\) for any fixed \(C\). Points from later layers might populate the gaps. The argument makes no assumption that the integer-digit map preserves triple sums through carries, and the dimension conclusion holds independently of that issue.

This identifies the specific difficulty with a nested cubic-moment construction. The registered Erdős theorem quantifies over all infinite integer \(B_3\) sets, most of which have no such given representation. Neither this argument nor the finite calculation below proves its full statement.

## Reproducible finite example

Take \(F=\mathbb F_5\), \(L=F[\alpha]/(\alpha^4-3)\). To verify the quotient is a field, first adjoin \(b\) with \(b^2=3\), a nonsquare in \(F\). Its norm in \(\mathbb F_{25}/F\) is \(-3=2\), also a nonsquare in \(F\). A square has square norm, so \(b\) is a nonsquare in \(\mathbb F_{25}\). Adjoining its square root \(\alpha\) consequently has degree four over \(F\). Use the flag in the order \(1,\alpha^2,\alpha,\alpha^3\). Direct Gaussian elimination on the actual moment vectors gives the following dimensions.

| Parameter dimension | Number of points | Joint moment span dimension |
| --- | --- | --- |
| 1 | 5 | 3 |
| 2 | 25 | 6 |
| 3 | 125 | 11 |
| 4 | 625 | 12 |

The change at dimension three attains \(5n-4=11\). This is a finite arithmetic check of that example.

```python
from itertools import product

p = 5

def mul(a, b):
    c = [0] * 7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for k in range(6, 3, -1):
        c[k-4] += 3*c[k]
    return tuple(x % p for x in c[:4])

def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                inv = pow(v[j], -1, p)
                basis[j] = [(x*inv) % p for x in v]
                break
            c = v[j]
            v = [(x-c*y) % p for x, y in zip(v, basis[j])]
    return len(basis)

order = (0, 2, 1, 3)
for n in range(1, 5):
    points = []
    for digits in product(range(p), repeat=n):
        x = [0]*4
        for j, d in zip(order, digits):
            x[j] = d
        x = tuple(x)
        square = mul(x, x)
        points.append(x + square + mul(square, x))
    print(n, len(points), rank(points))
```
