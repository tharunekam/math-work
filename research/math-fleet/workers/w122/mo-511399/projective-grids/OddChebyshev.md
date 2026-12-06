# Primitive odd Chebyshev triples

Let $C_0(T)=2$, $C_1(T)=T$ and $C_{j+1}(T)=T C_j(T)-C_{j-1}(T)$. Fix $B\ge3$, an odd $n\ge3$, and $k\ge1$. Put $H=C_n(B)-B$, $L=\operatorname{lcm}(B-2,B+2)$, $t=B+Lk$, and $G=\gcd(H,Lk)$. The primitive triple is

$$\frac1G\left(H,t-B,C_n(t)-B\right).$$

The last numerator is divisible by $G$ since $t\equiv B\pmod G$. Exclude the repeated coefficient case $Lk=H$. The two fixed inputs are $G/(B+2)$ and $G/(B-2)$. Both are integers since $B\pm2$ divide $C_n(B)-B$ for odd $n$. At either input the three factors have the form $[C_n(B)\pm2]/[B\pm2]$, $[t\pm2]/[B\pm2]$ and $[C_n(t)\pm2]/[B\pm2]$. Their product is square by the polynomial identities $C_n(T)\pm2=(T\pm2)D_n^{\pm}(T)^2$. These identities follow by writing $T=z+z^{-1}$ and taking the square of the geometric sum for odd $n$.

Write $a,b,c$ for the coefficients in the displayed order. If $M=(c-a-b)/(ab)$ is a positive integer, then $1+cM=(1+aM)(1+bM)$ supplies a third input. The range $3\le B\le24$, $n\in\{3,5,7\}$, $1\le k\le5000$ produced 116,823 integral regular parameters. Across all $1\le x\le512$ the search tested 59,586,448 nonfixed cases. Nineteen parameters had one additional input in the interval, all in degree three. Twelve already occurred in the larger free-parameter search and three more belonged to the original 95 marked curves.

For the four remaining triples the unrestricted simultaneous Pell covers determined all positive inputs.

| Coefficients | Positive inputs |
| --- | --- |
| 24, 25, 1092649 | 1, 2, 70, 1821 |
| 12, 23, 3269531 | 2, 4, 252, 11846 |
| 12, 41, 18132221 | 2, 4, 444, 36854 |
| 3, 16, 17073811 | 8, 16, 251, 355704 |

[Reproduce the rectangle and complete curves](odd-chebyshev-rectangle.mjs) [Exact results](odd-chebyshev-rectangle.json)

For a coefficient $a$, put $1+ax=ds^2$ with $d$ squarefree. Every prime dividing $d$ divides $(a-b)(a-c)$ and is coprime to $a$. Indeed, the same prime must divide another factor of the square product. The sieve tested all 1,468 classes for a minimum-support coefficient on 16 additional curves, with $1\le s\le2,000,000$. Every known input in range was recovered, with no additional inputs. The retained-class check on the earlier 21 curves recovered a fifth input for $(1,11,316075)$. [Square-class verifier](verify-squareclasses.mjs) [Full-support results](extended-squareclass-search.json)
