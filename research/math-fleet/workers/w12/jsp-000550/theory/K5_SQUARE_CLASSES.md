# A necessary square-class restriction across all 25 pairs at length five

**Claim.** Suppose the two length-five intervals starting after $n,m\ge0$ have equal LCM and $m\ge n+5$. Let $aP_5(m)=bP_5(n)$ be the reduced product equation, $a<b$. For every $1\le i,j\le5$, the integer $ab(n+i)(m+j)$ is nonsquare. Equivalently, the squarefree parts of the five integers $b(n+i)$ are all different from the squarefree parts of the five integers $a(m+j)$ across the two blocks.

The proof even applies to increasing disjoint solutions to the product equation for any of its seven possible ratios. It provides a necessary condition on hypothetical collisions. It does not exclude collisions for which the square classes are disjoint.

Put $x=n+3$, $y=m+3$, $F(z)=z(z^2-1)(z^2-4)$ and $C=\{-2,-1,0,1,2\}$. Then $aF(y)=bF(x)$. The allowed ratios $b/a$ are $2,3,4,6,12,3/2,4/3$ by the known defect bounds.

For $c\in C$, take $F_c(z)=F(z)/(z-c)$ and
$$
 G_c(z)=z^2+\frac c2z+\frac{3c^2-20}{8},\qquad
 H_c(z)=64(z-c)(G_c(z)^2-F_c(z)).
$$
Direct expansion gives the following complete list.

| $c$ | $G_c(z)^2-F_c(z)$ | $H_c(z)$ |
|---:|:---|:---|
| $-2$ | $1$ | $64(z+2)$ |
| $-1$ | $289/64-15z/8$ | $-120z^2+169z+289$ |
| $0$ | $9/4$ | $144z$ |
| $1$ | $289/64+15z/8$ | $120z^2+169z-289$ |
| $2$ | $1$ | $64(z-2)$ |

Suppose some pair violates the claim. Then for some $c,d\in C$, $b(x-c)$ and $a(y-d)$ have the same squarefree part. Write
$$
 b(x-c)=D v^2,\qquad a(y-d)=D u^2
$$
with positive integers $u,v,D$. Thus $u^2 F_d(y)=v^2 F_c(x)$.

For $z\ge100$, the table gives $|G_c^2-F_c|\le2z$, and $G_c\ge z^2-z-5/2\ge(9/10)z^2$. Also $\sqrt{F_c}\ge(z-2)^2\ge(9/10)z^2$. Factoring the difference of squares yields
$$
 |G_c(z)-\sqrt{F_c(z)}|\le \frac{10}{9z}<\frac{6}{5z}.
$$
Since $a,b\le12$, we have $u\le\sqrt{12(y+2)}<4\sqrt y$ and $v<4\sqrt x$ for $y>x\ge100$. The exact equality $u\sqrt{F_d(y)}=v\sqrt{F_c(x)}$ therefore gives
$$
 |uG_d(y)-vG_c(x)|<
 \frac{24}{5}\left(\frac1{\sqrt y}+\frac1{\sqrt x}\right)
 <\frac{48}{5\sqrt x}.
$$
For $x\ge10{,}000$ this is less than $1/8$. Since the difference belongs to $\frac18\mathbb Z$, it vanishes. Squaring and subtracting the original product equation gives the second polynomial identity
$$
 aH_d(y)=bH_c(x). \tag{1}
$$

## Exact separation of the linear and quadratic forms

Set $X=10{,}000$, $\alpha=(b/a)^{1/5}<2$. Bounding all factors of $F$ between their two extreme terms shows $(y-2)/(x+2)\le\alpha\le(y+2)/(x-2)$. In particular $|y/x-\alpha|<6/x$. Isolate $\alpha\in[l,h]$ by 24 steps of rational bisection on $[1,2]$ using the sign of $at^5-b$. Thus $y/x\in[l-6/X,h+6/X]$, a positive interval.

For each pair $c,d$, put $e=\max(\deg H_c,\deg H_d)$. For each of its two polynomials $H(z)=\sum_{i=0}^e H_i z^i$ use the exact rational enclosure, valid for $z\ge X$,
$$
 H(z)/z^e\in [H_e-E,H_e+E],\quad E=\sum_{i<e}|H_i|X^{i-e}.
$$
Compare the enclosure of $bH_c(x)/x^e$ with that of $a[H_d(y)/y^e](y/x)^e$. The intervals are disjoint in every one of the 175 cases. The integer parts of the least separation across the 25 choices per ratio are respectively $37,12,65,177,323,53,52$, in the ratio order above. These strictly positive values exclude (1). The script records the unrounded rational margins as well.

For $3\le x<X$, direct multiplication and an increasing product search give the following entire list of positive increasing solutions in that finite range, written as $(b/a,n,m)$:
$$
 (2,4,5),\quad(6,0,1),\quad(6,2,4),\quad(12,2,5),
 \quad(3/2,9,10),\quad(4/3,14,15).
$$
Their gaps are all below five. The small and large ranges together prove the claim.

Reproduce the integer product search, quartic identities, rational enclosures, and all 175 strict inequalities with

    python3 k5_square_classes.py

The program uses only standard-library exact arithmetic and produces the full rational certificate in its adjacent JSON file.

## What prevents a general contradiction

The normalized prime-power transport condition gives multiplicative equality for both whole blocks. A shared individual square class would force the additional identity (1). Multiplicative equality alone cannot supply that shared class. For instance, choose 25 distinct primes as entries of a five-by-five matrix and take the five row products and five column products. Both lists have the same total product and LCM, yet none of the row and column square classes agree across the lists. The example lacks the consecutive-integer structure, which a further argument would need to use.
