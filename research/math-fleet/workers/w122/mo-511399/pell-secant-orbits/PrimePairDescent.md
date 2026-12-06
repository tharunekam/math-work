# A prime-pair criterion excluding even rational partners

Let \(r\) be a prime congruent to 3 or 5 modulo 8. Suppose \(p=(r^2+1)/2\) is also prime. Then the rational solutions of
\[
 w^2=(1+r^2)(1+v^2)(1+rv)
\]
consist only of \(v=-1/r,\ w=0\). In particular there is no positive rational partner \(v\), of any denominator or height. The first examples of \(r\) are \(3,5,11,19,29,59,61,101\). The assertion applies whenever the indicated integers are prime and makes no assumption about how often this prime pattern occurs.

## Elliptic curve and first descent

Put \(A=1+r^2=2p,\ X=A(1+rv),\ Y=rAw\). This is an invertible change of affine rational coordinates. The resulting curve and its ordinary 2-isogenous companion are
\[
 E: Y^2=X(X^2-2AX+A^3), \qquad E': Y^2=X(X^2+4AX-4r^2A^2).
\]
For \(Y^2=X(X^2+aX+b)\), let \(\alpha\) send a nonzero abscissa to its square class, infinity to 1, and \((0,0)\) to the class of \(b\). A candidate signed squarefree divisor \(d\) of \(b\) in its image must admit coprime integers \(M,H\) and an integer \(N\) with
\[
 N^2=dM^4+aM^2H^2+(b/d)H^4.
\]
The descent formula is \(2^{\operatorname{rank}E}=|\alpha(E)|\,|\alpha(E')|/4\). [Two-isogeny descent](https://www.imsc.res.in/~anupdixit/rankproblem.pdf#page=2)

On \(E\) all nonzero abscissas are positive because the quadratic factor is \((X-A)^2+r^2A^2\). The only possible classes are \(1,2,p,2p\), and \(2p\) occurs at \((0,0)\). For \(d=2\), reducing the quartic modulo \(r\) gives
\[
 2N^2=(2M^2-H^2)^2\bmod r.
\]
The integer 2 is a quadratic nonresidue modulo \(r\). First \(N\) must vanish modulo \(r\), then both \(M,H\) must vanish, a contradiction. Closure under multiplication excludes \(p\) as well. Hence \(|\alpha(E)|=2\).

## Companion descent

Here \(-4r^2A^2\) represents \(-1\). It suffices to test positive divisors of \(2rp\) up to squares. The class \(d=rp\) gives
\[
 N^2=p\big(rM^4+8M^2H^2-16rH^4\big).
\]
Thus \(p\mid N\) and the expression in parentheses must vanish modulo \(p\). Modulo \(p\) it is \(r(M^2+4H^2/r)^2\), since \(r^2=-1\bmod p\). Now \(p\equiv5\bmod8\), and \(r\bmod p\) has order four. The subgroup of quadratic residues in \(\mathbb F_p^\times\) has order \((p-1)/2\equiv2\bmod4\), so \(r\) is a nonresidue. The element \(-4/r\) is also a nonresidue, as \(-1\) is a square. The equation forces \(p\mid M,H\), a contradiction.

The other six classes are excluded at 2 by the following complete table.

| Class \(d\) | Modulus |
|---|---:|
| \(2, 2r, 2p, 2rp\) | 16 |
| \(p\) | 64 |
| \(r\) | 128 |

The [elementary verifier](verify-prime-pair-descent.mjs) checks the table for all \(r\) in the two indicated residue classes. For modulus \(m\) it takes \(r\bmod 2m\), which determines \(p\bmod m\), and writes \(d=2^i r^j p^k\). The constant coefficient is \(-2^{4-i}r^{2-j}p^{2-k}\). If \(H\) is odd, invert it modulo \(m\) and test \(H=1\) and all \(M\). Otherwise \(M\) is odd, so test \(M=1\) and all even \(H\). Division of the quartic by a fourth power preserves its square condition. The table rejects every residue in both charts. It follows that \(\alpha(E')=\{1,-1\}\), and the descent gives rank zero.

## Torsion

For \(r>5\), \(3\nmid rA\). Also \(r\equiv\pm1\bmod5\), since \(r\equiv\pm2\bmod5\) would force \(p=5\). The good reductions at 3 and 5 have \(A\equiv2\) at both primes and group orders 2 and 4. Prime-to-residue-characteristic torsion injects under good reduction, so \(E(\mathbb Q)\) has just its known point of order two and infinity.

For \(r=3\), the good reductions at \(7,11,13\) have orders \(6,14,16\). For \(r=5\), the orders at \(3,7\) are \(2,10\). The same injection eliminates every additional possible torsion prime and every factor four in each case. Thus \(X=0\) is the only finite rational abscissa. The coordinate change gives the asserted solution.

~~~sh
node verify-prime-pair-descent.mjs
~~~
