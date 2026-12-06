# Simultaneous linear and quadratic B6 sections

Consider the positive integral coefficient parameter $m$ in the established B6 family. The linear mark is $24m+10$ and the quadratic mark is $576m^2+240m+28$. The two remaining linear factors already have square product at each mark. For both full three-factor products to be squares, one therefore needs positive integers $x,y$ with
$$
x^2=192m+81,\qquad y^2=2(48m+10)^2+25 .
$$

The nonsquare of 2 modulo 5 forces both $y$ and $48m+10$ to be divisible by 5. Write $u=y/5$ and $v=(48m+10)/5$. Then $u^2-2v^2=1$, $v\equiv2\bmod48$, and $x^2=20v+41$.

The consecutive integers $(u-1)/2$ and $(u+1)/2$ have product $v^2/2$. By coprimality they are a square $a^2$ and twice a square $2b^2$, with $a,b>0$, $v=2ab$. Since $v$ is two modulo four both $a,b$ are odd. Their difference $a^2-2b^2=\pm1$ equals $-1$ modulo eight, hence equals $-1$. In particular $\gcd(a,b)=1$ and
$$
x^2=-41a^2+40ab+82b^2.
$$
If $a=b$ then $a=b=1$, $x=9$, and $m=0$. Otherwise put $(x-9b)/(a-b)=p/q$ in lowest terms with $q>0$. Substitution gives $a/b=A/B$ with
$$
A=p^2-18pq-q^2,\qquad B=p^2+41q^2.
$$
For $g=\gcd(A,B)>0$ we have $a=A/g,\ b=B/g$. Since $\gcd(B,q)=1$ and $B-A=6q(3p+7q)$, every prime power dividing $g$ away from 2 and 3 divides 418, using $9B-(3p+7q)(3p-7q)=418q^2$. Thus the only such primes are 11 and 19, each to exponent at most one. When $3\mid g$, $q$ is prime to 3 and $B-A$ has valuation one at 3. If $p,q$ are both odd then $B=2\bmod8$, whereas opposite parities make $B$ odd. Consequently $g\mid 2\cdot3\cdot11\cdot19$.

The 16 necessary quartic Thue equations are
$$
2B^2-A^2=p^4+36p^3q-158p^2q^2-36pq^3+3361q^4=g^2.
$$
The verification program checks irreducibility, calls PARI/GP with unconditional flag 1, checks every returned pair by direct integer substitution and lifts the admissible pairs back to positive parameters. Its completed output determines whether the two sections ever coincide on a positive integral parameter. The two infinite marked families are recorded in the [B6 Vieta work](../b6-vieta/QuadraticGap.md).
