# Powers of 53 at later steps of a level-24 prime-half chain

Let $d$ be one of $1,5,7,35$, let $N_d=53^{2^{24}d}+1$, and let $q$ be any odd prime dividing $N_d$. Define the integral halves $h_j=1+(q-1)/2^j$ for $0\le j\le9$. **None of $h_1,\ldots,h_9$ is a power of 53.** This also holds when earlier halves are composite.

To see the integrality, $53^d$ has order $2^{25}$ modulo $q$, since its $2^{24}$-th power is $-1$. Thus $2^{25}\mid q-1$ and $h_j\ge 1+2^{16}$. If $h_j=53^s$, then $s>0$. The identity $v_2(53^s-1)=2+v_2(s)$ follows by factoring out $53-1$ for odd $s$ and then successively factoring each difference of squares. Every factor $53^{2^k m}+1$ with $m$ odd has valuation one, since $53\equiv1\pmod4$. Therefore $2^{23-j}\mid s$.

Set $A=2^j$, $B=A-1$, and $L=2^{j+2}d$. The product $sL$ is a multiple of $2^{25}d$, so $53^{sL}\equiv1\pmod q$. The equation $q=A53^s-B$ gives $A53^s\equiv B\pmod q$. Hence $q$ divides the fixed integer $D=A^L-B^L$. But

$$\gcd(D,N_d)=1\qquad (1\le j\le9,\quad d\in\{1,5,7,35\}).$$

These 36 exact calculations are small relative to $N_d$. The script evaluates $53^{2^{24}d}\bmod D$ and takes a gcd. It independently factors the difference of powers as $(A^d-B^d)\prod_{i=0}^{j+1}(A^{2^id}+B^{2^id})$ and reduces 24 successive squarings of $53^d$ modulo each factor. The largest modulus, for $j=9,d=35$, has 645,120 bits.

## The mixed cofactor

Now assume $n$ is unitary perfect, 53 is its unique repeated odd prime, $a=v_2(n)\equiv2\pmod4$, and $v_{53}(n)=2^{24}t$ with $t$ odd and $d\mid t$. The odd prime $q$ divides $n$ by the 53-component and odd-power divisibility. Suppose $h_j$ is the first composite half with $j\le9$. Before this step all the earlier $h_i$ are primes greater than 53, hence simple in $n$. Each $h_{i+1}=(h_i+1)/2$ is odd and divides $n$, by the unitary divisor product $\prod_{p\mid n}(1+p^{v_p(n)})=2n$. In particular $h_j\mid n$.

The binary factor $2^a+1$ supplies one 5, and $5+1$ supplies one 3. Since 3 and 5 occur simply in $n$, no other ordinary prime component can supply either of them. Thus every prime factor $p\mid n$ outside $\{2,3,5,53\}$ satisfies $p\equiv1\pmod3$ and $p\not\equiv4\pmod5$. Since $h_{j-1}>53$ is such a prime, $h_j\equiv1\pmod3$ and $5\nmid h_j$.

It follows that $h_j$ has at least two distinct ordinary prime factors, **or**
$$h_j=53^{2u}r\quad(u\ge1),$$
where $r$ is a single ordinary prime different from 3 and 5. Indeed every ordinary prime has exponent at most one in $h_j$, and the pure-power possibility was excluded above. If there is exactly one ordinary prime, it has residue 1 modulo 3, and $h_j\equiv1\pmod3$ forces the exponent of $53\equiv-1\pmod3$ to be even. Since $h_j\equiv1\pmod{2^{25-j}}$, also $r\equiv1\pmod8$. Thus the mixed exception requires $q\equiv1-2^j\pmod{53^2}$.

If $q\equiv1\pmod5$, then each $h_j\equiv1\pmod5$. An exponent $2u\equiv2\pmod4$ would imply $r\equiv4\pmod5$. Hence in this case $4\mid 2u$, $r\equiv1\pmod{16}$, and $q\equiv1-2^j\pmod{53^4}$.

For primes of the exact sectors $C_5=\Phi_{10}(X)$ and $C_{35}=\Phi_{70}(X)$ with $X=53^{2^{24}}$, the condition $q\equiv1\pmod5$ is automatic. Each $C_d$ divides $X^d+1$. Since $X\equiv1\pmod5$, neither $X^5+1$ nor $X^{35}+1$ is divisible by 5. Modulo 7, the element $4$ has order 3, $53\equiv4$, and $2^{24}\equiv1\pmod3$. Thus $X\equiv4\pmod7$ and $X^{35}+1\equiv4^2+1\equiv3\pmod7$. Together with the standing assumption that $q$ is odd, this gives $q\nmid2d$ for both exact sectors. Then $T^{2d}-1$ has simple roots in characteristic $q$, and its cyclotomic factors have disjoint root sets. A root of $\Phi_{2d}(T)$ cannot have order a proper divisor of $2d$. Thus $X$ has order $2d$ modulo $q$ and $5\mid q-1$. This conclusion applies to prime divisors of the exact sectors; $N_5$ and $N_{35}$ also contain primes of smaller sectors.

## Quadratic character and the mod-11 obstruction

Write $\chi$ for the quadratic character modulo 53. Since $53\equiv1\pmod4$, quadratic reciprocity gives $\chi(q)=(53/q)$. The order of 53 modulo $q$ has 2-adic valuation exactly 25, since its $d$-th power has order $2^{25}$ and $d$ is odd. Consequently $\chi(q)=-1$ precisely when $v_2(q-1)=25$. In a mixed exception $\chi(q)=\chi(1-2^j)$. The character is negative at $j=2,5,7,9$ and positive at $j=1,3,4,6,8$.

If $q$ has a first index $m\le9$ with $11\mid h_m$, the first composite actually occurs at some $j<m$. Otherwise $h_{m-1}$ would be a large ordinary prime divisor of $n$ and its half $h_m$ would force $11\mid n$. But 11 is 2 modulo 3, which was excluded above. Thus on a least-valuation seed ($v_2(q-1)=25$), only depths $j\in\{2,5,7\}$ with $j<m$ can give the mixed exception; if $v_2(q-1)>25$, only depths $j\in\{1,3,4,6,8\}$ with $j<m$ can do so. For example, when $m=2$ and $v_2(q-1)=25$, the first half must contain two distinct ordinary primes.

## Sharpness of the local tests

The following exact prime examples realize the exceptional **later** split $h_2=53^4 r$. For each displayed $r$, put $h_1=2\cdot53^4 r-1$ and $q=2h_1-1$. All three of $r,h_1,q$ are prime and 1 modulo 15. They satisfy $2^{25}d\mid q-1$, $v_2(q-1)=25$, $(53/q)=-1$, and $q\equiv C_d\pmod{11}$, where $C_1=(X+1)/2$ and $C_d=\Phi_{2d}(X)$ for $d>1$.

| $d$ | $r$ | $q$ | $q\bmod11$ | First index $m$ with $11\mid h_m$ |
| --- | ---: | ---: | ---: | ---: |
| 1 | 6,399,406,801 | 201,977,591,098,245,121 | 5 | 7 |
| 5 | 4,380,471,276,241 | 138,256,101,504,901,447,681 | 9 | 8 |
| 7 | 4,145,674,138,321 | 130,845,452,082,452,889,601 | 6 | 9 |
| 35 | 4,134,482,641 | 130,492,226,894,561,281 | 2 | 5 |

The exact check $53^{2^{24}d}\not\equiv-1\pmod q$ holds in every row. These examples establish that the displayed local restrictions, even with genuine primality of the intermediate step, permit an exceptional mixed cofactor. A proof excluding it for actual sector primes would need more of their divisibility or of the unitary hypotheses.

Even the aggregate product congruences modulo $11$, $53^4$ and $2^{26}$ admit such a residue model. In any row add an unforced residue $z\equiv1\pmod{11}$, choose $z\equiv C_d/q\pmod{53^4}$, and require $z\equiv C_d/q\pmod{2^{26}}$. These conditions are compatible by CRT. For $d>1$, $C_d\equiv1\pmod{2^{26}}$ and $C_d\equiv1\pmod{53}$, so $z\equiv1+2^{25}\pmod{2^{26}}$ and $\chi(z)=-1$. For $d=1$, $v_2(C_1-1)=25$ and $\chi(C_1)=\chi(1/2)=-1$, so $z\equiv1\pmod{2^{26}}$ and $\chi(z)=1$. Both cases obey the same reciprocity rule. One may also require $z\equiv1\pmod{3d}$. The auxiliary $z$ is a residue model, and no assertion of sector membership is made for it.

Run `python -I verify_powers.py` from this directory. For each $q$ and $h_1$, the script certifies primality by the full factorization of $p-1$ and a Lucas witness. It checks the smaller $r$ by integer trial division. All computations use the Python standard library.
